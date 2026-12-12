module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary.Angular
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Quarter
public import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
public import Purelib.Approximation.Matrix.Operational.Named
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Primitive
import Purelib.Polynomial.Ascending.Gaussian.Dense.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Segment.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Map
import Purelib.Integration.Program.Comparison
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual cap angular models and original logarithm source cells

The original cap outward coefficient is compared through the retained
fractional restoring map with an original supplied circle source program.
Actual integrand scaling supplies the real source model and its retained
allowance. Finite primitive comparison derives the source-sample estimate.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary

open Purelib.Approximation.Matrix.Operational

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Rational
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Program
open Purelib.Curves.Hyperelliptic.Periods

/-- The original outward unit source cell has its actual increasing-parameter displacement one. -/
theorem right_displacement (stage : Nat) (boundary : Model stage) :
    boundary.rightSource.model.displacement = 1 := by
  change (⟨(1 : Rational), 0⟩ : Canonical) - (⟨0, 0⟩ : Canonical) = 1
  apply Basic.ext
  · change (1 : Rational) - 0 = 1
    ring1
  · change (0 : Rational) - 0 = 0
    ring1

/-- Compare the retained outward polynomial primitive with an original source program on one restoring window.

The original program keeps its supplied circle differential and whole-cell
admission. Its retained single cell is scaled by minus the imaginary unit
through the existing integrand operation, preserving endpoints and
observations. The original program allowance and true angular coefficient
error pay the comparison; no endpoint increment identity is assumed.
-/
theorem restored_program_error_le (stage : Nat) (boundary : Model stage) (change : RationalPolynomial)
    {anchor stop : Rational} (same : change = Circle.Parameter.restore anchor)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1) (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    {base : Canonical} (baseNonzero : base ≠ 0) (differential : RationalCurve.Differential (Circle.circle base))
    (source : RefinementProgram) (admission : Circle.Logarithm.RestoredAdmission differential source anchor stop)
    (cell : Cell.Basic.CellModel) (model : (source.model stage).cells = [cell])
    (primitive : DensePrimitive (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
      Cell.Primitive.unitBox) :
    Norm.Basic.normSq
      (primitive.value.eval (change.eval (Cast.Path.ofCoordinate stop)) -
        primitive.value.eval (change.eval (Cast.Path.ofCoordinate 0)) -
        ((source.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) ≤
      quarterRadius (4 * (64 + source.errorScale)) stage := by
  let factor : Canonical := ⟨0, -1⟩
  let scaled := cell.scale factor
  have pathEq : source.model stage = Path.Basic.PathModel.mk [cell] := congrArg Path.Basic.PathModel.mk model
  have allowance := source.modelAllowance_le stage
  rewrite [pathEq, Path.Basic.PathModel.singleton_aggregateAllowance] at allowance
  have originalMember : cell ∈ (source.model stage).cells := by
    rewrite [model]
    exact .head _
  have scaledMember : scaled ∈ ((source.scale factor).model stage).cells :=
    Purelib.Data.List.Map.mem_map_of_mem originalMember
  have scaledAllowance : scaled.weightedAllowance = cell.weightedAllowance := by
    rewrite [Cell.Basic.CellModel.scale_weightedAllowance,
      show Canonical.normSq factor = (1 : Rational) by decide, Fraction.Field.one_mul]
    rfl
  have estimate := Circle.Parameter.restore_unit_integral_error_le change same
    anchorLower anchorUpper stopLower stopUpper endpoint scaled primitive
    (quarterRadius (2 * (64 + source.errorScale)) stage) (by
      intro parameter lower upper
      rewrite [Cell.Primitive.displacedPolynomial, Ascending.Gaussian.Dense.Evaluation.toDense_eval,
        Evaluation.eval_scale, right_displacement, Basic.one_mul]
      change Norm.Basic.normSq
        (Evaluation.eval boundary.rightSource.polynomial
            (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
          (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
          scaled.displacement * Evaluation.eval scaled.polynomial (⟨parameter, 0⟩ : Canonical)) ≤ _
      have angular := restored_right_error_le stage boundary change same anchorLower anchorUpper
        stopLower stopUpper endpoint lower upper
      have sourceReading := (Circle.Logarithm.restored_admission_scaled admission factor stage parameter lower upper).2
        scaled scaledMember
      have floor := Circle.Parameter.restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper
      have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
      have target : factor *
          (⟨0, stop * Circle.Logarithm.restoredTurning base differential anchor (parameter * stop)⟩ : Canonical) =
          Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical) := by
        have order : parameter * stop = stop * parameter := by ring1
        rewrite [order, Circle.Logarithm.restored_eta base baseNonzero differential anchor _ positive.ne',
          Circle.kernel_eval]
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, factor, Basic.mul_re, Basic.mul_im,
            RationalEmbedding.PolynomialEmbedding.coordinate] <;> ring1
      rewrite [target, scaledAllowance] at sourceReading
      have reversed := sourceReading
      rewrite [Norm.Bounds.normSq_sub_symm] at reversed
      have paid := reversed.trans allowance
      have identity :
          Evaluation.eval boundary.rightSource.polynomial
              (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
            (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
              scaled.displacement * Evaluation.eval scaled.polynomial (⟨parameter, 0⟩ : Canonical) =
          (Evaluation.eval boundary.rightSource.polynomial
              (change.eval (Cast.Path.ofCoordinate (stop * parameter))) *
            (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) -
              Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) +
          (Circle.kernel.eval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical) -
            scaled.displacement * Evaluation.eval scaled.polynomial (⟨parameter, 0⟩ : Canonical)) := by ring1
      rewrite [identity]
      calc
        _ ≤ 2 * (Norm.Basic.normSq _ + Norm.Basic.normSq _) := Norm.Bounds.normSq_add_le_two _ _
        _ ≤ 2 * (quarterRadius 64 stage + quarterRadius source.errorScale stage) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct angular paid) (by decide)
        _ = _ := by
          rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
            quarterRadius_eq_mul_pow]
          ring1)
  have sample : ((source.scale factor).model stage).integralSample = scaled.integralSample := by
    rewrite [RefinementProgram.scale_model, pathEq]
    exact Path.Basic.PathModel.singleton_integralSample scaled
  rewrite [sample]
  calc
    _ ≤ 2 * quarterRadius (2 * (64 + source.errorScale)) stage := estimate
    _ = _ := by
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      ring1

/-- All three actual original quarter programs satisfy their same ordered nonlinear primitive comparisons.

The original constructor supplies both the whole-cell differential
admissions and each actual single-cell model. The retained outward source
primitive is shared across all three original restoring windows.
-/
theorem quarter_program_errors (stage : Nat) (boundary : Model stage)
    (primitive : DensePrimitive (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
      Cell.Primitive.unitBox)
    (base : Canonical) (baseNonzero : base ≠ 0)
    (sourceChart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((Circle.circle base).point 0)))
    (differential : RationalCurve.Differential (Circle.circle base)) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      Norm.Basic.normSq
        (primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate window.2)) -
          primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate 0)) -
          ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) ≤
        quarterRadius (4 * (64 + program.errorScale)) stage)
      (Circle.Logarithm.quarter base baseNonzero sourceChart).2.programs
      [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] := by
  have admissions := Circle.Logarithm.quarter_admission base baseNonzero sourceChart differential
  have singletons := Circle.Logarithm.quarter_model_singletons base baseNonzero sourceChart
  cases admissions with
  | cons first remaining =>
    cases remaining with
    | cons middle remaining =>
      cases remaining with
      | cons terminal remaining =>
        cases remaining with
        | nil =>
          refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
          · obtain ⟨cell, model⟩ := singletons _ (.head _) stage
            exact restored_program_error_le stage boundary _ rfl (by decide) (by decide) (by decide)
              (by decide) (by decide) baseNonzero differential _ first cell model primitive
          · obtain ⟨cell, model⟩ := singletons _ (.tail _ (.head _)) stage
            exact restored_program_error_le stage boundary _ rfl (by decide) (by decide) (by decide)
              (by decide) (by decide) baseNonzero differential _ middle cell model primitive
          · obtain ⟨cell, model⟩ := singletons _ (.tail _ (.tail _ (.head _))) stage
            exact restored_program_error_le stage boundary _ rfl (by decide) (by decide) (by decide)
              (by decide) (by decide) baseNonzero differential _ terminal cell model primitive

/-- The finite ordered source bank pays its actual nested squared-sum comparison factors. -/
@[expose] def quarterScale : List RefinementProgram → Rational
  | [] => 0
  | program :: remaining => 2 * (4 * (64 + program.errorScale) + quarterScale remaining)

/-- Each retained source program's nonnegative original error scale makes the whole comparison payment nonnegative. -/
theorem quarterScale_nonnegative (programs : List RefinementProgram) : 0 ≤ quarterScale programs := by
  induction programs with
  | nil => exact Fraction.Order.Basic.le_refl 0
  | cons program remaining induction =>
    dsimp only [quarterScale]
    have angularNonnegative : (0 : Rational) ≤ 64 :=
      Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)
    have both : (0 : Rational) ≤ 64 + program.errorScale := by
      exact (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct angularNonnegative program.errorScale_nonneg)
    have localNonnegative := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide) both
    apply Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide)
    exact (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct localNonnegative induction)

/-- Ordered finite source errors sum with their same original program-dependent payments. -/
theorem sum_program_errors (stage : Nat) (value : Rational × Rational → Canonical)
    {programs : List RefinementProgram} {windows : List (Rational × Rational)}
    (errors : List.Forall₂ (fun program window =>
      Norm.Basic.normSq (value window - ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) ≤
        quarterRadius (4 * (64 + program.errorScale)) stage) programs windows) :
    Norm.Basic.normSq
      (windows.foldr (fun window total => value window + total) 0 -
        programs.foldr (fun program total =>
          ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) ≤
      quarterRadius (quarterScale programs) stage := by
  induction errors with
  | nil =>
    change Norm.Basic.normSq ((0 : Canonical) - 0) ≤ quarterRadius 0 stage
    rewrite [Basic.sub_self, Norm.Basic.normSq_zero, quarterRadius_eq_mul_pow,
      Fraction.Field.zero_mul_direct]
    exact Fraction.Order.Basic.le_refl 0
  | @cons program window programs windows first remaining induction =>
    dsimp only [List.foldr_cons, quarterScale]
    have identity :
        (value window + windows.foldr (fun window total => value window + total) 0) -
          (((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample +
            programs.foldr (fun program total =>
              ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) =
        (value window - ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample) +
          (windows.foldr (fun window total => value window + total) 0 -
            programs.foldr (fun program total =>
              ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) := by ring1
    rewrite [identity]
    calc
      _ ≤ 2 * (Norm.Basic.normSq _ + Norm.Basic.normSq _) := Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * (quarterRadius (4 * (64 + program.errorScale)) stage +
          quarterRadius (quarterScale programs) stage) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct first induction) (by decide)
      _ = _ := by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
          quarterRadius_eq_mul_pow]
        ring1

/-- A supplied exact original restoring endpoint reads its same target coordinate. -/
private theorem restore_endpoint (anchor stop target : Rational)
    (guard : 1 - anchor * stop ≠ 0) (same : (anchor + stop) / (1 - anchor * stop) = target) :
    (Circle.Parameter.restore anchor).eval (Cast.Path.ofCoordinate stop) = (⟨target, 0⟩ : Canonical) :=
  (Circle.Parameter.restore_eval anchor stop guard).trans
    (congrArg RationalEmbedding.PolynomialEmbedding.coordinate same)

/-- The actual original ordered restoring endpoints telescope the same retained polynomial primitive. -/
theorem quarter_endpoints (value : Canonical → Canonical) :
    [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)].foldr
      (fun (window : Rational × Rational) total =>
        value ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate window.2)) -
          value ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate 0)) + total) 0 =
      value 1 - value 0 := by
  dsimp only [List.foldr_cons, List.foldr_nil, Prod.fst, Prod.snd]
  rewrite [restore_endpoint 0 (1 / 3) (1 / 3) (by decide) (by decide),
    restore_endpoint 0 0 0 (by decide) (by decide),
    restore_endpoint (1 / 3) (3 / 11) (2 / 3) (by decide) (by decide),
    restore_endpoint (1 / 3) 0 (1 / 3) (by decide) (by decide),
    restore_endpoint (2 / 3) (1 / 5) 1 (by decide) (by decide),
    restore_endpoint (2 / 3) 0 (2 / 3) (by decide) (by decide)]
  change (value (⟨1 / 3, 0⟩ : Canonical) - value 0) +
    ((value (⟨2 / 3, 0⟩ : Canonical) - value (⟨1 / 3, 0⟩ : Canonical)) +
      ((value 1 - value (⟨2 / 3, 0⟩ : Canonical)) + 0)) = _
  ring1

/-- The actual outward polynomial sample approaches the same three original real-scaled quarter source samples.

All nonlinear coefficient comparisons come from the supplied original
circle differential and the quarter's retained source admissions. The
same outward polynomial primitive telescopes at the original restoring
endpoints. Its exact finite increment is the actual outward source sample,
independently of any period, winding or region-value assignment.
-/
theorem quarter_sample_error_le (stage : Nat) (boundary : Model stage)
    (base : Canonical) (baseNonzero : base ≠ 0)
    (sourceChart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((Circle.circle base).point 0)))
    (programs : List RefinementProgram)
    (programs_eq : programs = (Circle.Logarithm.quarter base baseNonzero sourceChart).2.programs)
    (differential : RationalCurve.Differential (Circle.circle base)) :
    Norm.Basic.normSq (boundary.rightSource.integralSample -
      programs.foldr (fun program total =>
        ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) ≤
      quarterRadius (quarterScale programs) stage := by
  cases programs_eq
  let primitive := DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
    Cell.Primitive.unitBox
  have errors := quarter_program_errors stage boundary primitive base baseNonzero sourceChart differential
  have estimate := sum_program_errors stage (fun window =>
    primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate window.2)) -
      primitive.value.eval ((Circle.Parameter.restore window.1).eval (Cast.Path.ofCoordinate 0))) errors
  rewrite [quarter_endpoints] at estimate
  change Norm.Basic.normSq
    ((DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
      Cell.Primitive.unitBox).value.eval 1 -
      (DensePrimitive.ofPolynomial (Cell.Primitive.displacedPolynomial boundary.rightSource.model)
        Cell.Primitive.unitBox).value.eval 0 - _) ≤ _ at estimate
  rewrite [Cell.Primitive.displacedPrimitive_increment,
    Segment.Basic.PolynomialSegment.model_integralSample] at estimate
  exact estimate

/-- Compare supplied geometric sample views of the original outward sources and retained circle quarter programs.

Both supplied approximation owners and the original program bank remain
inputs. Their actual finite sample readbacks identify the original outward
tables and scaled source models. The derived nonlinear coefficient bound
constructs the operational comparison. Its scale reads the supplied bank;
the original quarter constructor is used only in the erased adoption law.
-/
def quarter_geometric_equivalent (family : Integral.ModelFamily)
    (base : Canonical) (baseNonzero : base ≠ 0)
    (sourceChart : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((Circle.circle base).point 0)))
    (programs : List RefinementProgram)
    (programs_eq : programs = (Circle.Logarithm.quarter base baseNonzero sourceChart).2.programs)
    (differential : RationalCurve.Differential (Circle.circle base)) (outer turning : GeometricApproximation)
    (outerSamples : ∀ stage, outer.sample stage = (family stage).rightSource.integralSample)
    (turningSamples : ∀ stage, turning.sample stage = programs.foldr (fun program total =>
      ((program.scale (⟨0, -1⟩ : Canonical)).model stage).integralSample + total) 0) :
    Equivalence.NamedEquivalent (Named.geometricNamed outer).name (Named.geometricNamed turning).name :=
  Comparison.geometricNamed_equivalent_of_samples_close outer turning (quarterScale programs)
    (quarterScale_nonnegative programs) (by
      intro stage
      rewrite [outerSamples stage, turningSamples stage]
      exact quarter_sample_error_le stage (family stage) base baseNonzero sourceChart programs programs_eq differential)

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Boundary
