module

import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Path
import Purelib.Algebra.FiniteSum.Rational.Squares
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive.Pullback
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Admitted singleton programs under genuine nonlinear parameter changes

Both programs, their actual singleton models, polynomial cells and weighted
allowances remain unchanged. A genuine whole-unit parameter map with its true
tangent and finite displacement/remainder bounds transports the original
polynomial primitive. Actual before/after coefficient admissions then bound
the same original samples, independently of any winding or period reading.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricExact_equivalent_exact)

/-- The genuine mapped coefficient compares with one original source-cell primitive at its actual endpoints.

The endpoints may agree or descend. The same retained source cell supplies
both finite primitive readings, with no inverse or monotonicity assumption.
-/
theorem reparameterization_cell_sample_le
    {source target : RefinementProgram} {first second : Rational → Canonical}
    (targetAdmitted : target.Admits second) (map tangent : Rational → Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (chain : ∀ time, 0 ≤ time → time ≤ 1 →
      second time = first (map time) * (⟨tangent time, 0⟩ : Canonical))
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
    Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
      primitive.value.eval (⟨map 0, 0⟩ : Canonical) - (target.model stage).integralSample) ≤
        quarterRadius (4 * (tangentBound * source.errorScale + target.errorScale)) stage := by
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have paid := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at paid
    rewrite [same, PathModel.singleton_aggregateAllowance] at paid
    exact paid
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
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
      Norm.Basic.normSq ((Primitive.displacedPolynomial sourceCell).eval (⟨map time, 0⟩ : Canonical) *
        (⟨tangent time, 0⟩ : Canonical) - (Primitive.displacedPolynomial targetCell).eval ⟨time, 0⟩) ≤
        2 * (tangentBound * quarterRadius source.errorScale stage + quarterRadius target.errorScale stage) := by
    have mapped := inside time contained.1 contained.2
    have firstPaid := (sourcePaid (map time) mapped.1 mapped.2).trans (allowance source sourceCell sourceOriginal)
    have lastPaid := (targetPaid time contained.1 contained.2).trans (allowance target targetCell targetOriginal)
    rewrite [Primitive.displacedPolynomial, Primitive.displacedPolynomial,
      Ascending.Gaussian.Dense.Evaluation.toDense_eval, Ascending.Gaussian.Dense.Evaluation.toDense_eval,
      Evaluation.eval_scale, Evaluation.eval_scale]
    have firstBound : Norm.Basic.normSq
        ((sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          (⟨tangent time, 0⟩ : Canonical)) ≤ tangentBound * quarterRadius source.errorScale stage := by
      rewrite [Norm.Basic.normSq_mul]
      have scalar : Norm.Basic.normSq (⟨tangent time, 0⟩ : Canonical) = tangent time ^ 2 := by
        change tangent time ^ 2 + 0 ^ 2 = _
        ring1
      rewrite [scalar]
      exact (show Norm.Basic.normSq
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          tangent time ^ 2 = tangent time ^ 2 * Norm.Basic.normSq
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time))
        by ring1).trans_le
          (Arithmetic.mul_le_mul_direct (tangent_le time contained.1 contained.2) firstPaid
            (Norm.Basic.normSq_nonneg _) tangentNonnegative)
    have identity :
        sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ *
          (⟨tangent time, 0⟩ : Canonical) - second time =
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          (⟨tangent time, 0⟩ : Canonical) := by
      rewrite [chain time contained.1 contained.2]
      ring1
    have lastBound := (Norm.Bounds.normSq_sub_symm (second time)
      (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩)).trans_le lastPaid
    exact (Norm.Bounds.normSq_sub_le_via _ (second time) _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (identity.symm ▸ firstBound) lastBound) (by decide : (0 : Rational) ≤ 2))
  have estimate := Primitive.pullback_integral_error_le targetCell primitive
    (fun time => (⟨map time, 0⟩ : Canonical)) (fun time => (⟨tangent time, 0⟩ : Canonical))
    coordinateInside displacementBound remainderBound
    (2 * (tangentBound * quarterRadius source.errorScale stage + quarterRadius target.errorScale stage))
    remainderNonnegative movement residual uniform
  change Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
    primitive.value.eval (⟨map 0, 0⟩ : Canonical) - targetCell.integralSample) ≤ _ at estimate
  have sample : (target.model stage).integralSample = targetCell.integralSample := by
    change (PathModel.mk (target.model stage).cells).integralSample = _
    rewrite [targetOriginal]
    exact PathModel.singleton_integralSample targetCell
  rewrite [← sample] at estimate
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1)

universe u v

/-- Genuine mapped source steps telescope against one retained original reference primitive.

The original dependent path, each supplied source program and its actual
whole-cell admission stay indexed by their original endpoints. Genuine
map Jacobians, quantitative C1 bounds and normalized endpoint equations
pay the same finite primitive across every signed or stationary occurrence.
No source balance, output equality or logarithm reading is an input.
-/
theorem reparameterization_path_sample_le {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {startVertex : Point} {vertices : List Point}
    (path : Data.List.Path Step Included startVertex vertices)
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
      coefficient (path.step index) time = referenceCoefficient (map index time) *
        (⟨tangent index time, 0⟩ : Canonical))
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
        Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample))) ≤
      quarterRadius ((path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (path.positions.map (fun index =>
          4 * (tangentBound index * reference.errorScale + (program (path.step index)).errorScale)))) stage := by
  let potential (vertex : Point) : Canonical := actual.value.eval ⟨coordinate vertex, 0⟩
  let sample {sourceVertex targetVertex : Point} (step : Step sourceVertex targetVertex) : Canonical :=
    ((program step).model stage).integralSample
  have originalValue := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_quarter_le_sum path.positions
    (fun index => potential (path.targetIndex index) - potential (path.sourceIndex index))
    (fun index => sample (path.step index))
    (fun index => 4 * (tangentBound index * reference.errorScale + (program (path.step index)).errorScale)) stage
    (by
      intro index _
      have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
        (tangent_le index 0 (by decide) (by decide))
      have remainderNonnegative : 0 ≤ remainderBound index := by
        have paid := remainder index 1 0 (by decide) (by decide) (by decide) (by decide)
        rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at paid
        exact (Arithmetic.sq_nonneg_direct _).trans paid
      have localEstimate := reparameterization_cell_sample_le
        (source := reference) (target := program (path.step index))
        (first := referenceCoefficient) (second := coefficient (path.step index)) (admitted index)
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
  rewrite [endpointSum, path.map_positions sample] at estimate
  exact estimate

/-- A genuine mapped finite path spanning the whole reference cell pays its actual source sample.

The same retained finite primitive supplies its original unit increment.
Actual normalized endpoint equations identify that increment with the
reference program's sample, while every original target occurrence keeps
its own coefficient admission and quantitative map bounds.
-/
theorem reparameterization_path_whole_sample_le {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {startVertex : Point} {vertices : List Point}
    (path : Data.List.Path Step Included startVertex vertices)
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
      coefficient (path.step index) time = referenceCoefficient (map index time) *
        (⟨tangent index time, 0⟩ : Canonical))
    (firstEndpoint : coordinate startVertex = 0) (lastEndpoint : coordinate path.terminal = 1)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      ((reference.model stage).integralSample -
        Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample))) ≤
      quarterRadius ((path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (path.positions.map (fun index =>
          4 * (tangentBound index * reference.errorScale + (program (path.step index)).errorScale)))) stage := by
  have estimate := reparameterization_path_sample_le path program coefficient admitted coordinate map tangent
    initial finish inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference referenceCoefficient chain stage referenceCell referenceOriginal referencePaid actual actualOriginal
  rewrite [firstEndpoint, lastEndpoint] at estimate
  have valueOriginal := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  have increment : actual.value.eval 1 - actual.value.eval 0 = referenceCell.integralSample :=
    (congrArg (fun value => value.eval 1 - value.eval 0) valueOriginal).trans
      (Primitive.displacedPrimitive_increment referenceCell)
  have sourceSample : (reference.model stage).integralSample = referenceCell.integralSample := by
    change (PathModel.mk (reference.model stage).cells).integralSample = _
    rewrite [referenceOriginal]
    exact PathModel.singleton_integralSample referenceCell
  change Norm.Basic.normSq (actual.value.eval 1 - actual.value.eval 0 - _) ≤ _ at estimate
  rewrite [increment, ← sourceSample] at estimate
  exact estimate

/-- A reversed path pays the negative of the original reference sample using the original primitive. -/
theorem reversed_path_whole_sample_le {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {startVertex : Point} {vertices : List Point}
    (path : Data.List.Path Step Included startVertex vertices)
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
      coefficient (path.step index) time = referenceCoefficient (map index time) *
        (⟨tangent index time, 0⟩ : Canonical))
    (firstEndpoint : coordinate startVertex = 1) (lastEndpoint : coordinate path.terminal = 0)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      ((reference.model stage).integralSample +
        Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample))) ≤
      quarterRadius ((path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (path.positions.map (fun index =>
          4 * (tangentBound index * reference.errorScale + (program (path.step index)).errorScale)))) stage := by
  have estimate := reparameterization_path_sample_le path program coefficient admitted coordinate map tangent
    initial finish inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference referenceCoefficient chain stage referenceCell referenceOriginal referencePaid actual actualOriginal
  rewrite [firstEndpoint, lastEndpoint] at estimate
  have valueOriginal := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  have increment : actual.value.eval 1 - actual.value.eval 0 = referenceCell.integralSample :=
    (congrArg (fun value => value.eval 1 - value.eval 0) valueOriginal).trans
      (Primitive.displacedPrimitive_increment referenceCell)
  have sourceSample : (reference.model stage).integralSample = referenceCell.integralSample := by
    change (PathModel.mk (reference.model stage).cells).integralSample = _
    rewrite [referenceOriginal]
    exact PathModel.singleton_integralSample referenceCell
  change Norm.Basic.normSq (actual.value.eval 0 - actual.value.eval 1 - _) ≤ _ at estimate
  have reverse (first last sum : Canonical) : first - last - sum = -(last - first + sum) := by ring1
  rewrite [reverse, Norm.Basic.normSq_neg, increment, ← sourceSample] at estimate
  exact estimate

/-- A signed finite mapped path pays the same admitted affine subinterval of its original reference primitive.

The actual path endpoints lie inside the genuine enclosing reference cell.
Every ordered occurrence keeps its original programme and quantitative C1
bounds. Descending or coincident endpoints use the same saved primitive;
no outer-span reciprocal, source balance or output equality is assumed.
-/
theorem reparameterization_path_interval_sample_le {Point : Type u} {Step : Point → Point → Type v}
    {Included : Point → Prop} {startVertex : Point} {vertices : List Point}
    (path : Data.List.Path Step Included startVertex vertices)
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
      coefficient (path.step index) time = referenceCoefficient (map index time) *
        (⟨tangent index time, 0⟩ : Canonical))
    (firstInside : 0 ≤ coordinate startVertex ∧ coordinate startVertex ≤ 1)
    (lastInside : 0 ≤ coordinate path.terminal ∧ coordinate path.terminal ≤ 1)
    (interval : RefinementProgram) (intervalCoefficient : Rational → Canonical)
    (intervalAdmitted : interval.Admits intervalCoefficient)
    (intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
      intervalCoefficient time = referenceCoefficient
        (coordinate startVertex + (coordinate path.terminal - coordinate startVertex) * time) *
          (⟨coordinate path.terminal - coordinate startVertex, 0⟩ : Canonical))
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Evaluation.eval referenceCell.polynomial ⟨time, 0⟩ - referenceCoefficient time) ≤
        referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      ((interval.model stage).integralSample -
        Norm.Sum.Basic.gaussianSum (path.readSteps (fun step => ((program step).model stage).integralSample))) ≤
      quarterRadius (2 * (4 * ((coordinate path.terminal - coordinate startVertex) ^ 2 * reference.errorScale +
        interval.errorScale) + (path.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
          (path.positions.map (fun index =>
            4 * (tangentBound index * reference.errorScale + (program (path.step index)).errorScale))))) stage := by
  have word := reparameterization_path_sample_le path program coefficient admitted coordinate map tangent
    initial finish inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference referenceCoefficient chain stage referenceCell referenceOriginal referencePaid actual actualOriginal
  let linear := fun time : Rational =>
    coordinate startVertex + (coordinate path.terminal - coordinate startVertex) * time
  have linearInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ linear time ∧ linear time ≤ 1 := by
    have contained := coordinate_between firstInside lastInside ⟨lower, upper⟩
    change 0 ≤ coordinate startVertex + (coordinate path.terminal - coordinate startVertex) * time ∧
      coordinate startVertex + (coordinate path.terminal - coordinate startVertex) * time ≤ 1
    rewrite [show coordinate startVertex + (coordinate path.terminal - coordinate startVertex) * time =
      coordinate startVertex + time * (coordinate path.terminal - coordinate startVertex) by ring1]
    exact contained
  have linearDisplacement (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y) ^ 2 ≤ (coordinate path.terminal - coordinate startVertex) ^ 2 * (x - y) ^ 2 := by
    exact (show (linear x - linear y) ^ 2 =
      (coordinate path.terminal - coordinate startVertex) ^ 2 * (x - y) ^ 2 by
        dsimp only [linear]
        ring1).le
  have linearRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y - (coordinate path.terminal - coordinate startVertex) * (x - y)) ^ 2 ≤
        0 * (x - y) ^ 4 := by
    exact (show (linear x - linear y - (coordinate path.terminal - coordinate startVertex) * (x - y)) ^ 2 =
      0 * (x - y) ^ 4 by
        dsimp only [linear]
        ring1).le
  have affine := reparameterization_cell_sample_le intervalAdmitted linear
    (fun _ => coordinate path.terminal - coordinate startVertex) linearInside
    ((coordinate path.terminal - coordinate startVertex) ^ 2)
    ((coordinate path.terminal - coordinate startVertex) ^ 2) 0
    (Arithmetic.sq_nonneg_direct _) (by decide) (fun _ _ _ => Basic.le_refl _)
    linearDisplacement linearRemainder intervalChain stage referenceCell referenceOriginal referencePaid
  have linearInitial : linear 0 = coordinate startVertex := by dsimp only [linear]; ring1
  have linearTerminal : linear 1 = coordinate path.terminal := by dsimp only [linear]; ring1
  have valueOriginal := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  dsimp only at affine
  rewrite [← valueOriginal, linearInitial, linearTerminal] at affine
  let increment := actual.value.eval (⟨coordinate path.terminal, 0⟩ : Canonical) -
    actual.value.eval (⟨coordinate startVertex, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - (interval.model stage).integralSample) ≤ _ at affine
  change Norm.Basic.normSq (increment - _) ≤ _ at word
  have reverseAffine := (Norm.Bounds.normSq_sub_symm (interval.model stage).integralSample increment).trans_le affine
  have scalar (first second decay : Rational) : 2 * (first * decay + second * decay) =
      (2 * (first + second)) * decay := by ring1
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reverseAffine word)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        exact scalar _ _ _)

section

variable {source target : RefinementProgram} {first second : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
variable (map tangent : Rational → Rational)
variable (initial : map 0 = 0) (terminal : map 1 = 1)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (chain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted targetAdmitted initial terminal inside tangentNonnegative remainderNonnegative
include tangent_le displacement remainder chain

/-- Actual admissions and the genuine nonlinear tangent bound pay the original finite sample discrepancy.

Finite refinement removes the true second-order coordinate remainder. The
constant scales the first original allowance by the actual tangent bound
and retains the second original allowance unchanged; no sample, output,
integral or period equality is assumed.
-/
theorem reparameterization_sample_le (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (target.model stage).integralSample) ≤
      quarterRadius (4 * (tangentBound * source.errorScale + target.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have estimate := reparameterization_cell_sample_le targetAdmitted map tangent inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage sourceCell sourceOriginal sourcePaid
  dsimp only at estimate
  rewrite [initial, terminal] at estimate
  change Norm.Basic.normSq
    ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox).value.eval 1 -
      (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox).value.eval 0 -
        (target.model stage).integralSample) ≤ _ at estimate
  rewrite [Primitive.displacedPrimitive_increment] at estimate
  have sample : (source.model stage).integralSample = sourceCell.integralSample := by
    change (PathModel.mk (source.model stage).cells).integralSample = _
    rewrite [sourceOriginal]
    exact PathModel.singleton_integralSample sourceCell
  rewrite [← sample] at estimate
  exact estimate

/-- The derived paid sample discrepancy compares both original program outputs under the true parameter change. -/
def reparameterization_output_equivalent :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent source.output.name target.output.name :=
  Purelib.Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_close source target
    (4 * (tangentBound * source.errorScale + target.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct tangentNonnegative source.errorScale_nonneg) target.errorScale_nonneg))
    (reparameterization_sample_le sourceAdmitted targetAdmitted map tangent initial terminal inside
      tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain)

end

section

variable {source interval target : RefinementProgram} {first second third : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (intervalAdmitted : interval.Admits second)
variable (targetAdmitted : target.Admits third) (map tangent : Rational → Rational)
variable (initial terminal : Rational) (initial_eq : map 0 = initial) (terminal_eq : map 1 = terminal)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical))
variable (mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
  third time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted intervalAdmitted targetAdmitted initial_eq terminal_eq inside
include tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain

omit sourceAdmitted in
/-- Genuine affine and nonlinear admissions consume one supplied source cell and completed primitive.

Both original programmes retain their cells and allowances. The supplied
reference cell and primitive keep their exact programme/depth and factory
equations; equal or descending endpoint parameters need no inverse or
monotonicity assumption and trigger no reference selection or preparation.
-/
theorem interval_reparameterization_cell_sample_le (stage : Nat) (sourceCell : CellModel)
    (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial sourceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox) :
    Norm.Basic.normSq ((interval.model stage).integralSample - (target.model stage).integralSample) ≤
      quarterRadius (8 * ((tangentBound + (terminal - initial) ^ 2) * source.errorScale +
        interval.errorScale + target.errorScale)) stage := by
  have mapped := reparameterization_cell_sample_le targetAdmitted map tangent inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder mappedChain stage sourceCell sourceOriginal sourcePaid
  have initialInside := inside 0 (by decide) (by decide)
  have terminalInside := inside 1 (by decide) (by decide)
  rewrite [initial_eq] at initialInside
  rewrite [terminal_eq] at terminalInside
  let linear := fun time : Rational => initial + (terminal - initial) * time
  have linearInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ linear time ∧ linear time ≤ 1 := by
    have contained := coordinate_between initialInside terminalInside ⟨lower, upper⟩
    change 0 ≤ initial + (terminal - initial) * time ∧ initial + (terminal - initial) * time ≤ 1
    rewrite [show initial + (terminal - initial) * time = initial + time * (terminal - initial) by ring1]
    exact contained
  have linearDisplacement (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y) ^ 2 ≤ (terminal - initial) ^ 2 * (x - y) ^ 2 := by
    exact (show (linear x - linear y) ^ 2 = (terminal - initial) ^ 2 * (x - y) ^ 2 by
      dsimp only [linear]
      ring1).le
  have linearRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y - (terminal - initial) * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    exact (show (linear x - linear y - (terminal - initial) * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
      dsimp only [linear]
      ring1).le
  have affine := reparameterization_cell_sample_le intervalAdmitted linear (fun _ => terminal - initial)
    linearInside ((terminal - initial) ^ 2) ((terminal - initial) ^ 2) 0
    (Arithmetic.sq_nonneg_direct _) (by decide) (fun _ _ _ => Basic.le_refl _)
    linearDisplacement linearRemainder intervalChain stage sourceCell sourceOriginal sourcePaid
  have originalValue := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial sourceCell) Primitive.unitBox => retained.value)
    actualOriginal
  dsimp only at mapped affine
  rewrite [← originalValue] at mapped affine
  rewrite [initial_eq, terminal_eq] at mapped
  have linearInitial : linear 0 = initial := by dsimp only [linear]; ring1
  have linearTerminal : linear 1 = terminal := by dsimp only [linear]; ring1
  rewrite [linearInitial, linearTerminal] at affine
  let primitive := actual
  let increment := primitive.value.eval (⟨terminal, 0⟩ : Canonical) -
    primitive.value.eval (⟨initial, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - (target.model stage).integralSample) ≤ _ at mapped
  change Norm.Basic.normSq (increment - (interval.model stage).integralSample) ≤ _ at affine
  have reverseAffine := (Norm.Bounds.normSq_sub_symm (interval.model stage).integralSample increment).trans_le affine
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reverseAffine mapped)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1)

/-- Genuine affine and nonlinear admissions compare the same original source primitive at arbitrary endpoint parameters.

Both actual programs retain their own cells and allowances. The one original
whole-source cell supplies both primitive readings, so equal or descending
endpoints require no division, monotonicity or parameter inverse.
-/
theorem interval_reparameterization_sample_le (stage : Nat) :
    Norm.Basic.normSq ((interval.model stage).integralSample - (target.model stage).integralSample) ≤
      quarterRadius (8 * ((tangentBound + (terminal - initial) ^ 2) * source.errorScale +
        interval.errorScale + target.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  exact interval_reparameterization_cell_sample_le intervalAdmitted targetAdmitted map tangent
    initial terminal initial_eq terminal_eq inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain
    stage sourceCell sourceOriginal sourcePaid
    (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox) rfl

/-- The original affine-interval and mapped programs agree operationally at arbitrary endpoint parameters. -/
def interval_reparameterization_output_equivalent :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent interval.output.name target.output.name :=
  Purelib.Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_close interval target
    (8 * ((tangentBound + (terminal - initial) ^ 2) * source.errorScale +
      interval.errorScale + target.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.add_le_add_direct tangentNonnegative (Arithmetic.sq_nonneg_direct _)) source.errorScale_nonneg)
          interval.errorScale_nonneg) target.errorScale_nonneg))
    (interval_reparameterization_sample_le sourceAdmitted intervalAdmitted targetAdmitted map tangent
      initial terminal initial_eq terminal_eq inside tangentBound displacementBound remainderBound
      tangentNonnegative remainderNonnegative tangent_le displacement remainder intervalChain mappedChain)

end

section

variable {common : RefinementProgram} {first : Rational → Canonical}
variable (programs : Fin 2 → RefinementProgram) (coefficients : Fin 2 → Rational → Canonical)
variable (admitted : ∀ index, (programs index).Admits (coefficients index))
variable (maps tangents : Fin 2 → Rational → Rational)
variable (initial : maps 0 0 = maps 1 0) (terminal : maps 0 1 = maps 1 1)
variable (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index time ∧ maps index time ≤ 1)
variable (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
variable (tangentNonnegative : ∀ index, 0 ≤ tangentBounds index)
variable (remainderNonnegative : ∀ index, 0 ≤ remainderBounds index)
variable (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangents index time ^ 2 ≤ tangentBounds index)
variable (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2)
variable (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤ remainderBounds index * (x - y) ^ 4)
variable (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
  coefficients index time = first (maps index time) * (⟨tangents index time, 0⟩ : Canonical))

include admitted initial terminal inside tangentNonnegative remainderNonnegative tangent_le displacement remainder chain

/-- Two genuine bounded pullbacks with the same endpoints compare against one actual supplied source-cell primitive.

Both mapped programs retain their own cells and whole-cell admissions.
The common model supplies a single original source cell and paid polynomial;
both pullback estimates consume that exact same cell and primitive. Shared
parameter endpoints are scalar geometric data, not an output identity.
-/
theorem reparameterization_pair_cell_sample_le (stage : Nat) (sourceCell : CellModel)
    (sourceOriginal : (common.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance) :
    Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
        quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
          (programs 0).errorScale + (programs 1).errorScale)) stage := by
  have firstPaid := reparameterization_cell_sample_le (source := common) (first := first)
    (admitted 0) (maps 0) (tangents 0) (inside 0)
    (tangentBounds 0) (displacementBounds 0) (remainderBounds 0)
    (tangentNonnegative 0) (remainderNonnegative 0) (tangent_le 0) (displacement 0) (remainder 0)
    (chain 0) stage sourceCell sourceOriginal sourcePaid
  have secondPaid := reparameterization_cell_sample_le (source := common) (first := first)
    (admitted 1) (maps 1) (tangents 1) (inside 1)
    (tangentBounds 1) (displacementBounds 1) (remainderBounds 1)
    (tangentNonnegative 1) (remainderNonnegative 1) (tangent_le 1) (displacement 1) (remainder 1)
    (chain 1) stage sourceCell sourceOriginal sourcePaid
  dsimp only at firstPaid secondPaid
  rewrite [initial, terminal] at firstPaid
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
  let increment := primitive.value.eval (⟨maps 1 1, 0⟩ : Canonical) -
    primitive.value.eval (⟨maps 1 0, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - ((programs 0).model stage).integralSample) ≤ _ at firstPaid
  change Norm.Basic.normSq (increment - ((programs 1).model stage).integralSample) ≤ _ at secondPaid
  have reversed := (Norm.Bounds.normSq_sub_symm ((programs 0).model stage).integralSample increment).trans_le
    firstPaid
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reversed secondPaid)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        generalize (1 / 4 : Rational) ^ stage = decay
        ring1)

/-- The original common admission supplies one same source cell for both genuine mapped comparisons at each stage. -/
theorem reparameterization_pair_sample_le (commonAdmitted : common.Admits first) (stage : Nat) :
    Norm.Basic.normSq (((programs 0).model stage).integralSample -
      ((programs 1).model stage).integralSample) ≤
        quarterRadius (8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
          (programs 0).errorScale + (programs 1).errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := commonAdmitted stage
  exact reparameterization_pair_cell_sample_le programs coefficients admitted maps tangents initial terminal inside
    tangentBounds displacementBounds remainderBounds tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage sourceCell sourceOriginal sourcePaid

/-- Adopt both actual output and geometric observations through the genuine paired-map primitive estimate.

The original common source, both mapped programs and their independent
coefficient admissions remain the mathematical inputs. All four supplied
observations are consumed directly; no model, source, output or geometric
factory is invoked by the operational comparison.
-/
def reparameterization_pair_output_equivalent_ofObservations (commonAdmitted : common.Admits first)
    (firstOutput secondOutput : Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed)
    (firstGeometric secondGeometric : Purelib.Approximation.Gaussian.Geometric.GeometricApproximation)
    (firstOutput_original : firstOutput = (programs 0).output)
    (secondOutput_original : secondOutput = (programs 1).output)
    (firstGeometric_original : firstGeometric = (programs 0).geometric)
    (secondGeometric_original : secondGeometric = (programs 1).geometric) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent firstOutput.name secondOutput.name := by
  let scale := 8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
    (programs 0).errorScale + (programs 1).errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct (tangentNonnegative 0) (tangentNonnegative 1)) common.errorScale_nonneg)
        (programs 0).errorScale_nonneg) (programs 1).errorScale_nonneg)
  have paid (stage : Nat) : Norm.Basic.normSq (firstGeometric.sample stage - secondGeometric.sample stage) ≤
      quarterRadius scale stage := by
    rewrite [firstGeometric_original, secondGeometric_original]
    exact reparameterization_pair_sample_le programs coefficients admitted maps tangents initial terminal inside
      tangentBounds displacementBounds remainderBounds tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain commonAdmitted stage
  let firstView := Purelib.Integration.Program.Comparison.output_equivalent_geometric_ofObservations
    (programs 0) firstOutput firstGeometric firstOutput_original firstGeometric_original
  let secondView := Purelib.Integration.Program.Comparison.output_equivalent_geometric_ofObservations
    (programs 1) secondOutput secondGeometric secondOutput_original secondGeometric_original
  let compared := Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
    firstGeometric secondGeometric scale nonnegative paid
  exact firstView.trans (compared.trans secondView.symm)

end

section

variable {source target : RefinementProgram} {first second : Rational → Canonical}
variable (targetAdmitted : target.Admits second) (map tangent : Rational → Rational)
variable (closed : map 1 = map 0)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (chain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include targetAdmitted closed inside tangentNonnegative remainderNonnegative
include tangent_le displacement remainder chain

/-- A genuine closed parameter map cancels both readings of the same finite source-cell primitive.

The target may reverse or stop inside the source interval. Its actual
whole-cell admission and true displacement, tangent and remainder bounds
pay the original target sample directly; no zero program or source-output
identity is supplied.
-/
theorem closed_reparameterization_cell_sample_le (stage : Nat) (sourceCell : CellModel)
    (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance) :
    Norm.Basic.normSq (target.model stage).integralSample ≤
      quarterRadius (4 * (tangentBound * source.errorScale + target.errorScale)) stage := by
  have estimate := reparameterization_cell_sample_le targetAdmitted map tangent inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage sourceCell sourceOriginal sourcePaid
  dsimp only at estimate
  rewrite [closed, Basic.sub_self, Basic.zero_sub, Norm.Basic.normSq_neg] at estimate
  exact estimate

/-- The actual common admission supplies the retained source cell for every closed-map sample bound. -/
theorem closed_reparameterization_sample_le (sourceAdmitted : source.Admits first) (stage : Nat) :
    Norm.Basic.normSq (target.model stage).integralSample ≤
      quarterRadius (4 * (tangentBound * source.errorScale + target.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  exact closed_reparameterization_cell_sample_le targetAdmitted map tangent closed inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage sourceCell sourceOriginal sourcePaid

/-- The true closed-map bound compares the supplied original output with terminating coherent zero.

Both supplied target observations retain their actual original model and
controller provenance. The source supplies genuine whole-cell admissions;
this adopter constructs neither target observation, a replacement source
program nor a second endpoint primitive.
-/
def closed_reparameterization_output_zero_ofObservations (sourceAdmitted : source.Admits first)
    (output : CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = target.output) (geometricOriginal : geometric = target.geometric) :
    NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  let scale := 4 * (tangentBound * source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct tangentNonnegative source.errorScale_nonneg) target.errorScale_nonneg)
  have paid (stage : Nat) : Norm.Basic.normSq
      (geometric.sample stage - (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius scale stage := by
    rewrite [GeometricApproximation.exact_sample, Basic.sub_zero, geometricOriginal]
    exact closed_reparameterization_sample_le targetAdmitted map tangent closed inside
      tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain sourceAdmitted stage
  let adopted := Comparison.output_equivalent_geometric_ofObservations target output geometric
    outputOriginal geometricOriginal
  let compared := Comparison.geometricNamed_equivalent_of_samples_close geometric
    (GeometricApproximation.exact 0) scale nonnegative paid
  exact adopted.trans (compared.trans
    (geometricExact_equivalent_exact 0))

end

/-- The original nonlinear primitive comparison retains an actual finite coefficient discrepancy.

The source cell, target programme, genuine coordinate and its formal
first-jet bounds remain the original operands. Source and target model
allowances shrink separately from the supplied squared coefficient error;
no equality of the two coefficients or outputs is assumed.
-/
theorem reparameterization_cell_sample_le_of_error
    {source target : RefinementProgram} {first second : Rational → Canonical}
    (targetAdmitted : target.Admits second) (map tangent : Rational → Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (error : Rational)
    (coefficientError : ∀ time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq (first (map time) * (⟨tangent time, 0⟩ : Canonical) - second time) ≤ error)
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance) :
    let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
    Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
      primitive.value.eval (⟨map 0, 0⟩ : Canonical) - (target.model stage).integralSample) ≤
        quarterRadius (8 * (tangentBound * source.errorScale + target.errorScale)) stage + 8 * error := by
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have allowance (program : RefinementProgram) (cell : CellModel)
      (same : (program.model stage).cells = [cell]) :
      cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
    have paid := program.modelAllowance_le stage
    change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at paid
    rewrite [same, PathModel.singleton_aggregateAllowance] at paid
    exact paid
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial sourceCell) Primitive.unitBox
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
      Norm.Basic.normSq ((Primitive.displacedPolynomial sourceCell).eval (⟨map time, 0⟩ : Canonical) *
        (⟨tangent time, 0⟩ : Canonical) - (Primitive.displacedPolynomial targetCell).eval ⟨time, 0⟩) ≤
        4 * (tangentBound * quarterRadius source.errorScale stage + quarterRadius target.errorScale stage + error) := by
    have mapped := inside time contained.1 contained.2
    have firstPaid := (sourcePaid (map time) mapped.1 mapped.2).trans (allowance source sourceCell sourceOriginal)
    have lastPaid := (targetPaid time contained.1 contained.2).trans (allowance target targetCell targetOriginal)
    rewrite [Primitive.displacedPolynomial, Primitive.displacedPolynomial,
      Ascending.Gaussian.Dense.Evaluation.toDense_eval, Ascending.Gaussian.Dense.Evaluation.toDense_eval,
      Evaluation.eval_scale, Evaluation.eval_scale]
    have firstBound : Norm.Basic.normSq
        ((sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          (⟨tangent time, 0⟩ : Canonical)) ≤ tangentBound * quarterRadius source.errorScale stage := by
      rewrite [Norm.Basic.normSq_mul]
      have scalar : Norm.Basic.normSq (⟨tangent time, 0⟩ : Canonical) = tangent time ^ 2 := by
        change tangent time ^ 2 + 0 ^ 2 = _
        ring1
      rewrite [scalar]
      exact (show Norm.Basic.normSq
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          tangent time ^ 2 = tangent time ^ 2 * Norm.Basic.normSq
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time))
        by ring1).trans_le
          (Arithmetic.mul_le_mul_direct (tangent_le time contained.1 contained.2) firstPaid
            (Norm.Basic.normSq_nonneg _) tangentNonnegative)
    have firstIdentity :
        sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ *
          (⟨tangent time, 0⟩ : Canonical) - first (map time) * ⟨tangent time, 0⟩ =
        (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨map time, 0⟩ - first (map time)) *
          (⟨tangent time, 0⟩ : Canonical) := by ring1
    have firstMiddle := (Norm.Bounds.normSq_sub_le_via _
      (first (map time) * (⟨tangent time, 0⟩ : Canonical)) (second time)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (firstIdentity.symm ▸ firstBound)
            (coefficientError time contained.1 contained.2)) (by decide : (0 : Rational) ≤ 2))
    have lastBound := (Norm.Bounds.normSq_sub_symm (second time)
      (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩)).trans_le lastPaid
    have combined := (Norm.Bounds.normSq_sub_le_via _ (second time) _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstMiddle lastBound) (by decide : (0 : Rational) ≤ 2))
    have targetNonnegative := quarterRadius_nonneg target.errorScale_nonneg stage
    exact combined.trans (Arithmetic.le_of_sub_nonneg_direct
      ((Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) targetNonnegative).trans_eq (by ring1)))
  have estimate := Primitive.pullback_integral_error_le targetCell primitive
    (fun time => (⟨map time, 0⟩ : Canonical)) (fun time => (⟨tangent time, 0⟩ : Canonical))
    coordinateInside displacementBound remainderBound
    (4 * (tangentBound * quarterRadius source.errorScale stage + quarterRadius target.errorScale stage + error))
    remainderNonnegative movement residual uniform
  change Norm.Basic.normSq (primitive.value.eval (⟨map 1, 0⟩ : Canonical) -
    primitive.value.eval (⟨map 0, 0⟩ : Canonical) - targetCell.integralSample) ≤ _ at estimate
  have sample : (target.model stage).integralSample = targetCell.integralSample := by
    change (PathModel.mk (target.model stage).cells).integralSample = _
    rewrite [targetOriginal]
    exact PathModel.singleton_integralSample targetCell
  rewrite [← sample] at estimate
  exact estimate.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1)

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- The normalized rational pullback satisfies the actual logarithmic coefficient chain. -/
private theorem positive_pullback_mapped_chain
    {integrand : RationalPolynomial}
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue) :
    let map := Quotient.normalize numerator denominator physical (-firstValue) factor
    let tangent := Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
      physical factor
    ∀ time, 0 ≤ time → time ≤ 1 →
      coordinate (physical.upper - physical.lower) *
          (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
            expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩) =
        integrand.eval ⟨map time, 0⟩ * (⟨tangent time, 0⟩ : Canonical) := by
  intro map tangent time lower upper
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 :=
    Quotient.normalize_between numerator denominator physical firstValue lastValue factor
      ordered factorOriginal range time lower upper
  have physicalInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      physical.Contains (physical.lower + (physical.upper - physical.lower) * time) := by
    have actual := Geometry.Rational.Box.coordinate_between
      ⟨Rat.Fraction.Order.Basic.le_refl physical.lower, physical.valid⟩
      ⟨physical.valid, Rat.Fraction.Order.Basic.le_refl physical.upper⟩ ⟨lower, upper⟩
    rewrite [show physical.lower + time * (physical.upper - physical.lower) =
      physical.lower + (physical.upper - physical.lower) * time by ring1] at actual
    exact actual
  let point := physical.lower + (physical.upper - physical.lower) * time
  have contained := physicalInside time lower upper
  have actualDomain := domain point contained
  have nonzero : expression.eval ⟨point, 0⟩ ≠ 0 := by
    change expression.eval (Gaussian.Cast.Path.ofCoordinate point) ≠ 0
    rewrite [expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal point actualDomain]
    intro zero
    exact (positive.trans_le (range point contained).1).ne' (congrArg Gaussian.Basic.re zero)
  have original := expression.dense_normalize_logarithmic numerator denominator numeratorOriginal denominatorOriginal
    numeratorDerivative denominatorDerivative numeratorDerivativeOriginal denominatorDerivativeOriginal physical
    firstValue lastValue factor time ordered factorOriginal actualDomain nonzero
  have actualInside := inside time lower upper
  rewrite [kernel _ actualInside.1 actualInside.2]
  exact original

/-- The normalized map and genuine tangent satisfy the bounds used to pay for its samples. -/
private structure PositivePullbackBounds (map tangent : Rational → Rational)
    (tangentBound displacementBound remainderBound : Rational) : Prop where
  /-- The normalized map stays in the original unit interval. -/
  inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1
  /-- The square bound on the tangent is nonnegative. -/
  tangentNonnegative : 0 ≤ tangentBound
  /-- The squared-remainder scale is nonnegative. -/
  remainderNonnegative : 0 ≤ remainderBound
  /-- The exact tangent is controlled by its square bound. -/
  tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound
  /-- The normalized map obeys its displacement estimate. -/
  displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2
  /-- The actual first-order expansion has a controlled squared remainder. -/
  remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4

/-- The retained quotient data certify the original normalized map and tangent. -/
private theorem positive_pullback_bounds
    (firstValue lastValue factor : Rational) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue) :
    let map := Quotient.normalize numerator denominator physical (-firstValue) factor
    let tangent := Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
      physical factor
    let tangentBound := factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
      values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
      values.denominatorDerivativeBounds floor
    let displacementBound := factor ^ 2 * Quotient.differenceBound
      values.numeratorBounds values.denominatorBounds floor * (physical.upper - physical.lower) ^ 2
    let remainderBound := factor ^ 2 * Quotient.remainderBound values.numeratorBounds values.denominatorBounds
      values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorTaylor
      values.denominatorTaylor floor * (physical.upper - physical.lower) ^ 4
    PositivePullbackBounds map tangent tangentBound displacementBound remainderBound := by
  intro map tangent tangentBound displacementBound remainderBound
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ map time ∧ map time ≤ 1 :=
    Quotient.normalize_between numerator denominator physical firstValue lastValue factor
      ordered factorOriginal range time lower upper
  have tangent_le (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      tangent time ^ 2 ≤ tangentBound :=
    Quotient.normalizeTangent_sq_le numerator denominator numeratorDerivative denominatorDerivative physical
      numeratorDerivativeOriginal denominatorDerivativeOriginal values.numeratorBounds values.denominatorBounds
      values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
      values.denominatorBounds_original values.numeratorDerivativeBounds_original
      values.denominatorDerivativeBounds_original
      floor floorPositive denominatorFloor factor time lower upper
  have displacement (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
      (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2 :=
    Quotient.normalize_sub_sq_le numerator denominator physical values.numeratorBounds values.denominatorBounds
      values.numeratorBounds_original values.denominatorBounds_original floor floorPositive denominatorFloor
      (-firstValue) factor x y xLower xUpper yLower yUpper
  have remainder (x y : Rational) (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
      (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4 :=
    Quotient.normalize_remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative physical
      numeratorDerivativeOriginal denominatorDerivativeOriginal values.numeratorBounds values.denominatorBounds
      values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
      values.denominatorBounds_original values.numeratorDerivativeBounds_original
      values.denominatorDerivativeBounds_original
      values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
      floor floorPositive denominatorFloor (-firstValue) factor x y xLower xUpper yLower yUpper
  have tangentNonnegative : 0 ≤ tangentBound :=
    (Arithmetic.sq_nonneg_direct _).trans (tangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ remainderBound := by
    have actual := remainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at actual
    exact (Arithmetic.sq_nonneg_direct _).trans actual
  exact ⟨inside, tangentNonnegative, remainderNonnegative, tangent_le, displacement, remainder⟩

/-- The original pullback payment is nonnegative for nonnegative programme scales. -/
private theorem positive_pullback_payment_nonneg
    (tangentBound span referenceScale endpointScale programScale : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (referenceNonnegative : 0 ≤ referenceScale)
    (endpointNonnegative : 0 ≤ endpointScale) (programNonnegative : 0 ≤ programScale) :
    0 ≤ 8 * ((tangentBound + span ^ 2) * referenceScale + endpointScale + programScale) := by
  have zeroSum : (0 : Rational) ≤ 0 + 0 := by decide
  have eightNonnegative : (0 : Rational) ≤ 8 := by decide
  have spanNonnegative : 0 ≤ span ^ 2 := Arithmetic.sq_nonneg_direct span
  let coefficient : Rational := tangentBound + span ^ 2
  have coefficientNonnegative : 0 ≤ coefficient := zeroSum.trans
    (Arithmetic.add_le_add_direct (first := 0) (second := tangentBound) (third := 0) (fourth := span ^ 2)
      tangentNonnegative spanNonnegative)
  let weightedReference : Rational := coefficient * referenceScale
  have weightedNonnegative : 0 ≤ weightedReference :=
    Arithmetic.mul_nonneg_direct (left := coefficient) (right := referenceScale)
      coefficientNonnegative referenceNonnegative
  let withEndpoint : Rational := weightedReference + endpointScale
  have withEndpointNonnegative : 0 ≤ withEndpoint := zeroSum.trans
    (Arithmetic.add_le_add_direct (first := 0) (second := weightedReference) (third := 0) (fourth := endpointScale)
      weightedNonnegative endpointNonnegative)
  let total : Rational := withEndpoint + programScale
  have totalNonnegative : 0 ≤ total := zeroSum.trans
    (Arithmetic.add_le_add_direct (first := 0) (second := withEndpoint) (third := 0) (fourth := programScale)
      withEndpointNonnegative programNonnegative)
  exact Arithmetic.mul_nonneg_direct (left := 8) (right := total) eightNonnegative totalNonnegative

/-- The original endpoint and mapped programs satisfy the normalized finite sample payment. -/
private theorem positive_pullback_sample_payment
    {integrand : RationalPolynomial} (reference : RefinementProgram)
    (referenceAdmitted : reference.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (firstParameter lastParameter : Rational) {endpointCoefficient : Rational → Canonical}
    (endpoint : RefinementProgram) (endpointAdmitted : endpoint.Admits endpointCoefficient)
    (endpointChain : ∀ time, 0 ≤ time → time ≤ 1 → endpointCoefficient time =
      integrand.eval ⟨firstParameter + (lastParameter - firstParameter) * time, 0⟩ *
        (⟨lastParameter - firstParameter, 0⟩ : Canonical))
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : firstParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 0)
    (terminal : lastParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩))) :
    let payment := 8 * ((factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
      values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
      values.denominatorDerivativeBounds floor + (lastParameter - firstParameter) ^ 2) * reference.errorScale +
        endpoint.errorScale + program.errorScale)
    0 ≤ payment ∧ ∀ stage,
      Norm.Basic.normSq (endpoint.geometric.sample stage - program.geometric.sample stage) ≤
        quarterRadius payment stage := by
  let map := Quotient.normalize numerator denominator physical (-firstValue) factor
  let tangent := Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
    physical factor
  let tangentBound := factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
    values.denominatorDerivativeBounds floor
  let displacementBound := factor ^ 2 * Quotient.differenceBound values.numeratorBounds values.denominatorBounds floor *
    (physical.upper - physical.lower) ^ 2
  let remainderBound := factor ^ 2 * Quotient.remainderBound values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorTaylor values.denominatorTaylor
      floor * (physical.upper - physical.lower) ^ 4
  have bounds : PositivePullbackBounds map tangent tangentBound displacementBound remainderBound :=
    positive_pullback_bounds firstValue lastValue factor ordered factorOriginal
      numerator denominator numeratorDerivative denominatorDerivative numeratorDerivativeOriginal
      denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor range
  have mappedChain := positive_pullback_mapped_chain (integrand := integrand)
    firstValue lastValue factor positive ordered factorOriginal kernel expression numerator denominator
    numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal numeratorDerivativeOriginal
    denominatorDerivativeOriginal physical domain range
  let payment : Rational := 8 * ((tangentBound + (lastParameter - firstParameter) ^ 2) * reference.errorScale +
    endpoint.errorScale + program.errorScale)
  have paymentNonnegative : 0 ≤ payment :=
    positive_pullback_payment_nonneg tangentBound (lastParameter - firstParameter)
      reference.errorScale endpoint.errorScale program.errorScale bounds.tangentNonnegative
      reference.errorScale_nonneg endpoint.errorScale_nonneg program.errorScale_nonneg
  refine ⟨paymentNonnegative, fun stage => ?_⟩
  change Norm.Basic.normSq ((endpoint.model stage).integralSample - (program.model stage).integralSample) ≤
    quarterRadius payment stage
  exact interval_reparameterization_sample_le (source := reference) (interval := endpoint) (target := program)
    (first := fun time => integrand.eval ⟨time, 0⟩) (second := endpointCoefficient)
    (third := fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩))
    referenceAdmitted endpointAdmitted admitted map tangent firstParameter lastParameter initial.symm terminal.symm
    bounds.inside tangentBound displacementBound remainderBound bounds.tangentNonnegative bounds.remainderNonnegative
    bounds.tangent_le bounds.displacement bounds.remainder endpointChain mappedChain stage

/-- Actual positive rational pullbacks compare two retained admitted programmes on the same reference primitive.

The original quotient numerator/denominator and their formal derivative
and Horner/Taylor caches derive the normalized map and genuine C1 bounds.
The endpoint programme retains its own admission and actual coefficient
chain, independently of any affine source representation. Both original
output/geometric/controller pairs remain supplied caches; only their true
finite comparison is constructed, including coincident or reversed endpoints.
-/
def positive_pullback_output_equivalent_ofObservations
    {integrand : RationalPolynomial} (reference : RefinementProgram)
    (referenceAdmitted : reference.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (firstParameter lastParameter : Rational) {endpointCoefficient : Rational → Canonical}
    (endpoint : RefinementProgram) (endpointAdmitted : endpoint.Admits endpointCoefficient)
    (endpointChain : ∀ time, 0 ≤ time → time ≤ 1 → endpointCoefficient time =
      integrand.eval ⟨firstParameter + (lastParameter - firstParameter) * time, 0⟩ *
        (⟨lastParameter - firstParameter, 0⟩ : Canonical))
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : firstParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 0)
    (terminal : lastParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩)))
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = endpoint.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = endpoint.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      endpoint sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (PeriodMatrix.geometricNamed targetGeometric).name)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  let payment := 8 * ((factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
    values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
    values.denominatorDerivativeBounds floor + (lastParameter - firstParameter) ^ 2) * reference.errorScale +
      endpoint.errorScale + program.errorScale)
  have paid := positive_pullback_sample_payment (integrand := integrand) (endpointCoefficient := endpointCoefficient)
    reference referenceAdmitted firstParameter lastParameter
    endpoint endpointAdmitted endpointChain firstValue lastValue factor positive ordered factorOriginal kernel
    expression numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
    numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor
    domain range initial terminal program admitted
  have samples (stage : Nat) : Norm.Basic.normSq (sourceGeometric.sample stage - targetGeometric.sample stage) ≤
      quarterRadius payment stage := by
    rewrite [sourceGeometricOriginal, targetGeometricOriginal]
    exact paid.2 stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close sourceGeometric targetGeometric
    payment paid.1 samples
  exact sourceComparison.trans (compared.trans targetComparison.symm)

/-- The positive-pullback constructor retains its complete paid cache-composition value.

Only the already proved payment witnesses vary in this readback; proof
irrelevance preserves the exact returned comparison for any such witness.
The constructor itself derives its genuine finite estimate internally.
-/
private theorem positive_pullback_output_equivalent_original_proof
    {integrand : RationalPolynomial} (reference : RefinementProgram)
    (referenceAdmitted : reference.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (firstParameter lastParameter : Rational) {endpointCoefficient : Rational → Canonical}
    (endpoint : RefinementProgram) (endpointAdmitted : endpoint.Admits endpointCoefficient)
    (endpointChain : ∀ time, 0 ≤ time → time ≤ 1 → endpointCoefficient time =
      integrand.eval ⟨firstParameter + (lastParameter - firstParameter) * time, 0⟩ *
        (⟨lastParameter - firstParameter, 0⟩ : Canonical))
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : firstParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 0)
    (terminal : lastParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩)))
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = endpoint.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = endpoint.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      endpoint sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (PeriodMatrix.geometricNamed targetGeometric).name)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    let payment := 8 * ((factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
      values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
      values.denominatorDerivativeBounds floor + (lastParameter - firstParameter) ^ 2) * reference.errorScale +
        endpoint.errorScale + program.errorScale)
    ∀ (nonnegative : 0 ≤ payment)
      (samples : ∀ depth, Norm.Basic.normSq (sourceGeometric.sample depth - targetGeometric.sample depth) ≤
        quarterRadius payment depth),
    positive_pullback_output_equivalent_ofObservations reference referenceAdmitted firstParameter lastParameter
      endpoint endpointAdmitted endpointChain firstValue lastValue factor positive ordered factorOriginal kernel
      expression numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor
      domain range initial terminal program admitted sourceOutput targetOutput sourceGeometric targetGeometric
      sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal sourceComparison
      _sourceComparisonOriginal targetComparison _targetComparisonOriginal =
      sourceComparison.trans ((Comparison.geometricNamed_equivalent_of_samples_close
        sourceGeometric targetGeometric payment nonnegative samples).trans targetComparison.symm) := by
  intro payment nonnegative samples
  rfl

/-- Opaque readback preserves the original comparison value without exposing its proof or builder body. -/
theorem positive_pullback_output_equivalent_ofObservations_original
    {integrand : RationalPolynomial} (reference : RefinementProgram)
    (referenceAdmitted : reference.Admits (fun time => integrand.eval ⟨time, 0⟩))
    (firstParameter lastParameter : Rational) {endpointCoefficient : Rational → Canonical}
    (endpoint : RefinementProgram) (endpointAdmitted : endpoint.Admits endpointCoefficient)
    (endpointChain : ∀ time, 0 ≤ time → time ≤ 1 → endpointCoefficient time =
      integrand.eval ⟨firstParameter + (lastParameter - firstParameter) * time, 0⟩ *
        (⟨lastParameter - firstParameter, 0⟩ : Canonical))
    (firstValue lastValue factor : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    (factorOriginal : factor = 1 / (lastValue - firstValue))
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → integrand.eval ⟨time, 0⟩ =
      coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : firstParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 0)
    (terminal : lastParameter = Quotient.normalize numerator denominator physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩)))
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = endpoint.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = endpoint.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      endpoint sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (PeriodMatrix.geometricNamed targetGeometric).name)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    let payment := 8 * ((factor ^ 2 * (physical.upper - physical.lower) ^ 2 * Quotient.tangentBound
      values.numeratorBounds values.denominatorBounds values.numeratorDerivativeBounds
      values.denominatorDerivativeBounds floor + (lastParameter - firstParameter) ^ 2) * reference.errorScale +
        endpoint.errorScale + program.errorScale)
    ∀ (nonnegative : 0 ≤ payment)
      (samples : ∀ depth, Norm.Basic.normSq (sourceGeometric.sample depth - targetGeometric.sample depth) ≤
        quarterRadius payment depth),
    positive_pullback_output_equivalent_ofObservations reference referenceAdmitted firstParameter lastParameter
      endpoint endpointAdmitted endpointChain firstValue lastValue factor positive ordered factorOriginal kernel
      expression numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor
      domain range initial terminal program admitted sourceOutput targetOutput sourceGeometric targetGeometric
      sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal sourceComparison
      _sourceComparisonOriginal targetComparison _targetComparisonOriginal =
      sourceComparison.trans ((Comparison.geometricNamed_equivalent_of_samples_close
        sourceGeometric targetGeometric payment nonnegative samples).trans targetComparison.symm) :=
  positive_pullback_output_equivalent_original_proof reference referenceAdmitted firstParameter lastParameter endpoint
    endpointAdmitted endpointChain firstValue lastValue factor positive ordered factorOriginal kernel expression
    numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
    numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor
    domain range initial terminal program admitted sourceOutput targetOutput sourceGeometric targetGeometric
    sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal sourceComparison
    _sourceComparisonOriginal targetComparison _targetComparisonOriginal

section

variable {source target : RefinementProgram} {first second : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
variable (map tangent : Rational → Rational)
variable (initial : map 0 = 0) (terminal : map 1 = 1)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (chain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted targetAdmitted initial terminal inside tangentNonnegative remainderNonnegative
include tangent_le displacement remainder chain

/-- Compare two retained observations through their actual coefficient parameter change.

The original admissions and genuine first-order map bounds derive the
finite sample payment. Both heads, geometric streams and completed
controllers are read from the supplied observations; no programme,
observation or output controller is reconstructed.
-/
def reparameterization_output_equivalent_ofObservations
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    NamedEquivalent sourceObservation.output.name targetObservation.output.name := by
  let scale := 4 * (tangentBound * source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct tangentNonnegative source.errorScale_nonneg) target.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq
      (sourceObservation.geometric.sample stage - targetObservation.geometric.sample stage) ≤
        quarterRadius scale stage := by
    rewrite [sourceObservation.geometric_original, targetObservation.geometric_original]
    exact reparameterization_sample_le sourceAdmitted targetAdmitted map tangent initial terminal inside
      tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    sourceObservation.geometric targetObservation.geometric scale nonnegative samples
  exact sourceObservation.comparison.trans (compared.trans targetObservation.comparison.symm)

/-- Parameter-change comparison retains the complete supplied-controller composition on every input.

The comparison's finite payment is the genuine derivative-bound scale.
Any proofs of that same payment and sample estimate give the same full
value; the original two observation controllers remain its outer factors.
-/
theorem reparameterization_output_equivalent_ofObservations_original
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    let scale := 4 * (tangentBound * source.errorScale + target.errorScale)
    ∀ (nonnegative : 0 ≤ scale)
      (samples : ∀ stage, Norm.Basic.normSq
        (sourceObservation.geometric.sample stage - targetObservation.geometric.sample stage) ≤
          quarterRadius scale stage),
    reparameterization_output_equivalent_ofObservations sourceAdmitted targetAdmitted map tangent
      initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative
      remainderNonnegative tangent_le displacement remainder chain sourceObservation targetObservation =
        sourceObservation.comparison.trans
          ((Comparison.geometricNamed_equivalent_of_samples_close sourceObservation.geometric
            targetObservation.geometric scale nonnegative samples).trans targetObservation.comparison.symm) := by
  intro scale nonnegative samples
  exact Eq.trans rfl rfl

end

section

variable {common : RefinementProgram} {first : Rational → Canonical}
variable (programs : Fin 2 → RefinementProgram) (coefficients : Fin 2 → Rational → Canonical)
variable (admitted : ∀ index, (programs index).Admits (coefficients index))
variable (maps tangents : Fin 2 → Rational → Rational)
variable (initial : maps 0 0 = maps 1 0) (terminal : maps 0 1 = maps 1 1)
variable (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index time ∧ maps index time ≤ 1)
variable (tangentBounds displacementBounds remainderBounds : Fin 2 → Rational)
variable (tangentNonnegative : ∀ index, 0 ≤ tangentBounds index)
variable (remainderNonnegative : ∀ index, 0 ≤ remainderBounds index)
variable (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangents index time ^ 2 ≤ tangentBounds index)
variable (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (maps index x - maps index y) ^ 2 ≤ displacementBounds index * (x - y) ^ 2)
variable (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤ remainderBounds index * (x - y) ^ 4)
variable (chain : ∀ index time, 0 ≤ time → time ≤ 1 →
  coefficients index time = first (maps index time) * (⟨tangents index time, 0⟩ : Canonical))

include admitted initial terminal inside tangentNonnegative remainderNonnegative tangent_le displacement remainder chain

/-- Compare two supplied observations through their genuine common-source pullbacks.

The same common source admission and two bounded parameter maps derive
the finite sample payment. Both supplied heads, geometric streams and
completed output controllers remain the original operands; none of those
observations or controllers is reconstructed.
-/
def reparameterization_pair_output_equivalent_ofObservationCaches (commonAdmitted : common.Admits first)
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    NamedEquivalent firstObservation.output.name secondObservation.output.name := by
  let scale := 8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
    (programs 0).errorScale + (programs 1).errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct (tangentNonnegative 0) (tangentNonnegative 1)) common.errorScale_nonneg)
        (programs 0).errorScale_nonneg) (programs 1).errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq
      (firstObservation.geometric.sample stage - secondObservation.geometric.sample stage) ≤
        quarterRadius scale stage := by
    rewrite [firstObservation.geometric_original, secondObservation.geometric_original]
    exact reparameterization_pair_sample_le programs coefficients admitted maps tangents initial terminal inside
      tangentBounds displacementBounds remainderBounds tangentNonnegative remainderNonnegative
      tangent_le displacement remainder chain commonAdmitted stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    firstObservation.geometric secondObservation.geometric scale nonnegative samples
  exact firstObservation.comparison.trans (compared.trans secondObservation.comparison.symm)

/-- Paired pullback comparison retains both complete supplied-controller operands.

Any proof of the same derived finite sample payment gives the same whole
comparison value. Its outer factors are exactly the two supplied original
observation controllers, with their original composition order.
-/
theorem reparameterization_pair_output_equivalent_ofObservationCaches_original
    (commonAdmitted : common.Admits first)
    (firstObservation : (programs 0).Observation) (secondObservation : (programs 1).Observation) :
    let scale := 8 * ((tangentBounds 0 + tangentBounds 1) * common.errorScale +
      (programs 0).errorScale + (programs 1).errorScale)
    ∀ (nonnegative : 0 ≤ scale)
      (samples : ∀ stage, Norm.Basic.normSq
        (firstObservation.geometric.sample stage - secondObservation.geometric.sample stage) ≤
          quarterRadius scale stage),
    reparameterization_pair_output_equivalent_ofObservationCaches programs coefficients admitted maps tangents
      initial terminal inside tangentBounds displacementBounds remainderBounds tangentNonnegative
      remainderNonnegative tangent_le displacement remainder chain commonAdmitted firstObservation secondObservation =
        firstObservation.comparison.trans
          ((Comparison.geometricNamed_equivalent_of_samples_close firstObservation.geometric
            secondObservation.geometric scale nonnegative samples).trans secondObservation.comparison.symm) := by
  intro scale nonnegative samples
  exact Eq.trans rfl rfl

end

section Descending

open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

variable {source target : RefinementProgram} {first second : Rational → Canonical}
variable (sourceAdmitted : source.Admits first) (targetAdmitted : target.Admits second)
variable (map tangent : Rational → Rational)
variable (initial : map 0 = 1) (terminal : map 1 = 0)
variable (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
variable (tangentBound displacementBound remainderBound : Rational)
variable (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
variable (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
variable (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
variable (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
  (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
variable (chain : ∀ time, 0 ≤ time → time ≤ 1 →
  second time = first (map time) * (⟨tangent time, 0⟩ : Canonical))

include sourceAdmitted targetAdmitted initial terminal inside tangentNonnegative remainderNonnegative
include tangent_le displacement remainder chain

/-- A genuine descending nonlinear parameter change bounds the sum of the same two original source samples.

The actual map exchanges the closed unit endpoints and stays in the
original source domain. Its signed tangent and finite displacement and
remainder payments transport one original source-cell primitive. Both
programmes keep their actual singleton cells and allowances; no third
interval programme or reversed programme is constructed.
-/
theorem reversed_reparameterization_sum_sample_le (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample + (target.model stage).integralSample) ≤
      quarterRadius (4 * (tangentBound * source.errorScale + target.errorScale)) stage := by
  obtain ⟨cell, original, paid⟩ := sourceAdmitted stage
  have estimate := reparameterization_cell_sample_le targetAdmitted map tangent inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage cell original paid
  dsimp only at estimate
  rewrite [initial, terminal] at estimate
  change Norm.Basic.normSq
    ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox).value.eval 0 -
      (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox).value.eval 1 -
        (target.model stage).integralSample) ≤ _ at estimate
  have scalar (start finish other : Canonical) : start - finish - other = -((finish - start) + other) := by
    ring1
  rewrite [scalar, Primitive.displacedPrimitive_increment, Norm.Basic.normSq_neg] at estimate
  have sample : (source.model stage).integralSample = cell.integralSample := by
    change (PathModel.mk (source.model stage).cells).integralSample = _
    rewrite [original]
    exact PathModel.singleton_integralSample cell
  rewrite [← sample] at estimate
  exact estimate

/-- Descending nonlinear source transport cancels the two supplied original observations with its actual payment.

The retained head, geometric stream and completed controller of each
observation are consumed unchanged. The exchanged endpoints derive the
sample-sum estimate from the signed coefficient chain, without assuming
an output balance or creating a third affine or reversed programme.
-/
def reversed_reparameterization_output_zero_ofObservations
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name := by
  let scale := 4 * (tangentBound * source.errorScale + target.errorScale)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct tangentNonnegative source.errorScale_nonneg) target.errorScale_nonneg)
  let names := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
    sourceObservation.comparison targetObservation.comparison
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    (sourceObservation.geometric.add targetObservation.geometric) (Geometric.GeometricApproximation.exact 0)
    scale nonnegative (by
      intro stage
      rewrite [sourceObservation.geometric_original, targetObservation.geometric_original]
      change Norm.Basic.normSq (((source.model stage).integralSample +
        (target.model stage).integralSample) - 0) ≤ _
      rewrite [Basic.sub_zero]
      exact reversed_reparameterization_sum_sample_le sourceAdmitted targetAdmitted map tangent
        initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative
        remainderNonnegative tangent_le displacement remainder chain stage)
  exact names.trans (compared.trans Geometric.Coherent.Comparison.geometricZero_equivalent_exact)

/-- Descending transport retains both supplied controllers in its complete operational comparison value.

The finite sample proof and nonnegativity witness are erased. Every
choice of those same payment witnesses gives the exact same completed
controller composition on the two original observation values.
-/
theorem reversed_reparameterization_output_zero_ofObservations_original
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    let scale := 4 * (tangentBound * source.errorScale + target.errorScale)
    ∀ (nonnegative : 0 ≤ scale)
      (samples : ∀ stage, Norm.Basic.normSq
        ((sourceObservation.geometric.add targetObservation.geometric).sample stage -
          (GeometricApproximation.exact 0).sample stage) ≤ quarterRadius scale stage),
    reversed_reparameterization_output_zero_ofObservations sourceAdmitted targetAdmitted map tangent
      initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative
      remainderNonnegative tangent_le displacement remainder chain sourceObservation targetObservation =
        (Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
          sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
          sourceObservation.comparison targetObservation.comparison).trans
            ((Comparison.geometricNamed_equivalent_of_samples_close
              (sourceObservation.geometric.add targetObservation.geometric) (GeometricApproximation.exact 0)
              scale nonnegative samples).trans Geometric.Coherent.Comparison.geometricZero_equivalent_exact) := by
  intro scale nonnegative samples
  exact Eq.trans rfl rfl

end Descending

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

end
