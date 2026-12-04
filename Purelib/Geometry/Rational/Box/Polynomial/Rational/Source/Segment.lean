module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Polynomial.Gaussian.Cell.Allowance
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Tactic.Ring

/-!
# Admitted original side segments from reciprocal models

Actual retained segments read the same whole-box rational models along their
physical coordinate points. Uniform squared denominator/numerator bounds
pay the signed displaced coefficients, including descending and zero sides.
The original cell-family constructor retains the supplied cells unchanged.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data renaming Vector → VectorData

/-- The original signed displacement weights the genuine whole-box coefficient scale by its square. -/
def segmentScale (data : VectorData Rational 5) (span : Rational) : Rational :=
  span ^ 2 * Reciprocal.valueScale data

/-- The whole-box denominator floor makes the signed segment payment nonnegative. -/
theorem segmentScale_nonnegative {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    (span : Rational) : 0 ≤ segmentScale data span :=
  Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct span) (Reciprocal.valueScale_nonnegative bounds)

/-- Read the same rational coefficient at the supplied actual coordinate point with its signed physical span. -/
@[expose] def segmentCoefficient (input : RationalFunction 2) (point : Rational → Canonical)
    (span : Rational) (time : Rational) : Canonical :=
  ⟨span * input.eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩

/-- Adopt each supplied original segment in its actual next model stage with its genuine coefficient allowance. -/
def segmentCells {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    (segments : Nat → PolynomialSegment) (stage : Nat) : CellModel :=
  (segments (stage + 1)).model.withAllowance (quarterRadius (Reciprocal.valueScale data) (stage + 1))
    (quarterRadius_nonneg (Reciprocal.valueScale_nonnegative bounds) _)

/-- Exact segment displacement gives the original cell's actual weighted allowance. -/
theorem segmentCells_allowance {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    (segments : Nat → PolynomialSegment) (span : Rational)
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩) (stage : Nat) :
    (segmentCells bounds segments stage).weightedAllowance = quarterRadius (segmentScale data span) (stage + 1) := by
  change Canonical.normSq (segments (stage + 1)).displacement * _ = _
  rewrite [displacements]
  change (span * span + 0 * 0) * quarterRadius (Reciprocal.valueScale data) (stage + 1) = _
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  dsimp only [segmentScale]
  ring1

/-- Actual model readbacks and physical point coverage pay the same signed whole-cell coefficient error. -/
theorem segmentCells_error {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    {parameter numerator : Sparse Rational 2}
    {parameter_eq : parameter = Reciprocal.parameter input (data.get 1)}
    {numerator_eq : numerator = Reciprocal.scaledNumerator input (data.get 1)}
    {tables : Nat → Sparse Rational 2}
    (models : Reciprocal.ModelReadback input data parameter parameter_eq numerator numerator_eq tables)
    (segments : Nat → PolynomialSegment) (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩)
    (readings : ∀ stage time, Evaluation.eval (segments stage).polynomial ⟨time, 0⟩ =
      ⟨(tables stage).eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩)
    (stage : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq ((segmentCells bounds segments stage).displacement *
      Evaluation.eval (segmentCells bounds segments stage).polynomial ⟨time, 0⟩ -
        segmentCoefficient input point span time) ≤ quarterRadius (segmentScale data span) (stage + 1) := by
  have paid := Reciprocal.box_value_error_le bounds models (stage + 1) (point time) (inside time lower upper)
  change Norm.Basic.normSq ((segments (stage + 1)).displacement *
    Evaluation.eval (segments (stage + 1)).polynomial ⟨time, 0⟩ - segmentCoefficient input point span time) ≤ _
  rewrite [displacements, readings]
  dsimp only [segmentCoefficient, Norm.Basic.normSq]
  rewrite [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im]
  calc
    _ = span ^ 2 * (input.eval (fun component =>
      if component.val = 0 then (point time).re else (point time).im) -
        (tables (stage + 1)).eval (fun component =>
          if component.val = 0 then (point time).re else (point time).im)) ^ 2 := by ring1
    _ ≤ span ^ 2 * quarterRadius (Reciprocal.valueScale data) (stage + 1) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct paid (Arithmetic.sq_nonneg_direct span)
    _ = _ := by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; dsimp only [segmentScale]; ring1

/-- The true raw whole-box denominator floor also bounds the same physical signed source coefficient. -/
theorem segmentCoefficient_bound {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq (segmentCoefficient input point span time) ≤ segmentScale data span := by
  have raw := bounds.2.2.2.2.2 (point time) (inside time lower upper)
  have paid := RationalFunction.value_square_le input
    (fun component => if component.val = 0 then (point time).re else (point time).im)
    (data.get 0) (data.get 2) bounds.1 raw.1 raw.2.2.1
  change (span * input.eval _) ^ 2 + 0 ^ 2 ≤ _
  exact (show (span * input.eval _) ^ 2 + 0 ^ 2 = span ^ 2 * input.eval _ ^ 2 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct paid (Arithmetic.sq_nonneg_direct span))

/-- Construct the original source program from supplied actual segment cells and genuine raw model evidence.

The cells and all original coefficient/model owners are supplied directly.
The constructor derives whole-cell allowance, error and value bounds; it
accepts no source comparison, coherence or integral equation.
-/
def segmentProgram {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    {parameter numerator : Sparse Rational 2}
    {parameter_eq : parameter = Reciprocal.parameter input (data.get 1)}
    {numerator_eq : numerator = Reciprocal.scaledNumerator input (data.get 1)}
    {tables : Nat → Sparse Rational 2}
    (models : Reciprocal.ModelReadback input data parameter parameter_eq numerator numerator_eq tables)
    (segments : Nat → PolynomialSegment) (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩)
    (readings : ∀ stage time, Evaluation.eval (segments stage).polynomial ⟨time, 0⟩ =
      ⟨(tables stage).eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩)
    (cells : Nat → CellModel) (cells_eq : ∀ stage, cells stage = segmentCells bounds segments stage) :
    RefinementProgram :=
  RefinementProgram.fromCells cells (segmentCoefficient input point span) (segmentScale data span)
    (segmentScale_nonnegative bounds span)
    (fun stage => (congrArg (fun value : CellModel => value.weightedAllowance) (cells_eq stage)).trans
      (segmentCells_allowance bounds segments span displacements stage))
    (by
      intro stage time lower upper
      rewrite [cells_eq]
      exact segmentCells_error bounds models segments point span inside displacements readings stage time lower upper)
    (segmentCoefficient_bound bounds point span inside)

/-- The actual side-program scale depends on its original coefficient bound, independently of cached model stage. -/
theorem segmentProgram_errorScale {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    {parameter numerator : Sparse Rational 2}
    {parameter_eq : parameter = Reciprocal.parameter input (data.get 1)}
    {numerator_eq : numerator = Reciprocal.scaledNumerator input (data.get 1)}
    {tables : Nat → Sparse Rational 2}
    (models : Reciprocal.ModelReadback input data parameter parameter_eq numerator numerator_eq tables)
    (segments : Nat → PolynomialSegment) (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩)
    (readings : ∀ stage time, Evaluation.eval (segments stage).polynomial ⟨time, 0⟩ =
      ⟨(tables stage).eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩)
    (cells : Nat → CellModel) (cells_eq : ∀ stage, cells stage = segmentCells bounds segments stage) :
    (segmentProgram bounds models segments point span inside displacements readings cells cells_eq).errorScale =
      4 * (span ^ 2 * Reciprocal.valueScale data) := by
  dsimp only [segmentProgram]
  exact RefinementProgram.fromCells_errorScale _ _ _ _ _ _ _

/-- The same constructed source program genuinely admits its original physical signed coefficient. -/
theorem segmentProgram_admits {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    {parameter numerator : Sparse Rational 2}
    {parameter_eq : parameter = Reciprocal.parameter input (data.get 1)}
    {numerator_eq : numerator = Reciprocal.scaledNumerator input (data.get 1)}
    {tables : Nat → Sparse Rational 2}
    (models : Reciprocal.ModelReadback input data parameter parameter_eq numerator numerator_eq tables)
    (segments : Nat → PolynomialSegment) (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩)
    (readings : ∀ stage time, Evaluation.eval (segments stage).polynomial ⟨time, 0⟩ =
      ⟨(tables stage).eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩)
    (cells : Nat → CellModel) (cells_eq : ∀ stage, cells stage = segmentCells bounds segments stage) :
    (segmentProgram bounds models segments point span inside displacements readings cells cells_eq).Admits
      (segmentCoefficient input point span) := by
  apply RefinementProgram.fromCells_admits

/-- The original signed side program samples its same retained next-stage polynomial segment.

Only the local allowance changes when adopting the original segment model;
its signed displacement, polynomial and exact finite primitive remain the same.
-/
theorem segmentProgram_sample {box : Box} {input : RationalFunction 2} {direction : Fin 2}
    {data : VectorData Rational 5} (bounds : Reciprocal.CoefficientBounds box input direction data)
    {parameter numerator : Sparse Rational 2}
    {parameter_eq : parameter = Reciprocal.parameter input (data.get 1)}
    {numerator_eq : numerator = Reciprocal.scaledNumerator input (data.get 1)}
    {tables : Nat → Sparse Rational 2}
    (models : Reciprocal.ModelReadback input data parameter parameter_eq numerator numerator_eq tables)
    (segments : Nat → PolynomialSegment) (point : Rational → Canonical) (span : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → box.Contains (point time))
    (displacements : ∀ stage, (segments stage).displacement = ⟨span, 0⟩)
    (readings : ∀ stage time, Evaluation.eval (segments stage).polynomial ⟨time, 0⟩ =
      ⟨(tables stage).eval (fun component => if component.val = 0 then (point time).re else (point time).im), 0⟩)
    (cells : Nat → CellModel) (cells_eq : ∀ stage, cells stage = segmentCells bounds segments stage) (stage : Nat) :
    ((segmentProgram bounds models segments point span inside displacements readings cells cells_eq).model
      stage).integralSample = (segments (stage + 1)).model.integralSample := by
  dsimp only [segmentProgram]
  rewrite [RefinementProgram.fromCells_model, Path.Basic.PathModel.singleton_integralSample, cells_eq]
  rfl

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family
