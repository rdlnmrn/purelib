module

import Purelib.Approximation.Matrix.Operational.Named
public import Purelib.Approximation.Gaussian.Logarithm.Local.Polynomial
public import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
public import Purelib.Integration.Path.Primitive.Polynomial
public import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Geometry.Projective.Homography.Cayley.Bounds
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Division
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Integration.Program.Gaussian.Admission

open Purelib.Approximation.Matrix
open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Primitive models of the original local logarithm program

The source stage retains its original finite Horner polynomial and actual
coefficient derivative. The existing spatial pullback owns the integration
cell. This view adds the source-stage identity and shares the derivative
cache with that cell; it introduces no second integration or logarithm.
-/

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Local.Primitive

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The original finite Horner polynomial in the existing dense Gaussian coefficient representation. -/
@[expose] def dense (depth : Nat) : Dense.Basic.DensePolynomial Basic.Canonical :=
  Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational (Local.Polynomial.localLog depth))

/-- Reading the converted original source table gives the same finite Horner sample. -/
theorem dense_eval (depth : Nat) (point : Basic.Canonical) :
    (dense depth).eval point = Horner.Sample.sample point depth :=
  (Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval _ point).trans
    (Local.Polynomial.eval_localLog point depth)

/-- A retained source polynomial, its actual derivative and its original spatial integration pullback.

Unlike the original pullback, this view retains the pre-derivative source
polynomial and identifies it with the original logarithm stage. The same
cached derivative indexes the original pullback; all integration tables and
endpoint data remain with that owner. -/
structure Stage {start finish : Basic.Canonical} (coordinate : Spatial.Coordinate start finish) (depth : Nat) where
  /-- The retained original finite logarithm polynomial. -/
  value : Dense.Basic.DensePolynomial Basic.Canonical
  /-- The retained value is the original source stage. -/
  value_eq : value = dense depth
  /-- The cached coefficient derivative of the retained source value. -/
  derivative : Dense.Basic.DensePolynomial Basic.Canonical
  /-- The derivative cache uses the same retained value. -/
  derivative_eq : derivative = Dense.Gaussian.GCD.derivative value
  /-- The original integration cell consuming that same cached derivative. -/
  pullback : Spatial.Pullback coordinate derivative (quarterRadius 9 depth)

constructive_injectivity Stage

namespace Stage

variable {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish} {depth : Nat}

/-- Compute the original source polynomial and derivative once, then share the derivative with its original cell. -/
@[expose] def build (coordinate : Spatial.Coordinate start finish) (depth : Nat) : Stage coordinate depth :=
  let value := dense depth
  let derivative := Dense.Gaussian.GCD.derivative value
  ⟨value, rfl, derivative, rfl, Spatial.Pullback.build coordinate derivative (quarterRadius 9 depth)
    (quarterRadius_nonneg (by decide) depth)⟩

/-- The actual retained source value reads the matching original Horner sample. -/
theorem value_eval (stage : Stage coordinate depth) (point : Basic.Canonical) :
    stage.value.eval point = Horner.Sample.sample point depth := by
  rw [stage.value_eq]
  exact dense_eval depth point

/-- The retained derivative reads the original finite even geometric table. -/
theorem derivative_eval (stage : Stage coordinate depth) (point : Basic.Canonical) :
    stage.derivative.eval point =
      GaussianEvaluation.eval (Local.Polynomial.evenGeometric depth) point := by
  rw [stage.derivative_eq, stage.value_eq, dense,
    Ascending.Gaussian.RationalEmbedding.Derivative.toDense_derivative]
  exact GaussianEvaluation.eval_eq_of_coefficientwise
    (Local.Polynomial.derivative_localLog depth) point

/-- The genuine original cell integral is the ordered difference of the original source samples.

This follows from the cell's actual coefficient derivative and finite
polynomial primitive theorem. Neither the integral nor its source is defined
by the desired endpoint difference. -/
theorem integralSample (stage : Stage coordinate depth) :
    stage.pullback.model.integralSample =
      Horner.Sample.sample finish depth - Horner.Sample.sample start depth := by
  have derivative (point : Basic.Canonical) :
      (Dense.Gaussian.GCD.derivative stage.value).eval point = stage.derivative.eval point :=
    congrArg (fun polynomial => polynomial.eval point) stage.derivative_eq.symm
  exact (stage.pullback.integralSample_primitive stage.value derivative).trans
    (congrArg₂ (fun left right : Basic.Canonical => left - right)
      (stage.value_eval finish) (stage.value_eval start))

/-- The original finite integration path consists of the same retained pullback cell. -/
@[expose] def path (stage : Stage coordinate depth) : PathModel := ⟨[stage.pullback.model]⟩

/-- Reading the singleton path consumes the same original source-stage integral. -/
theorem path_integralSample (stage : Stage coordinate depth) :
    stage.path.integralSample = Horner.Sample.sample finish depth - Horner.Sample.sample start depth :=
  (PathModel.singleton_integralSample stage.pullback.model).trans stage.integralSample

/-- The original cell pays its geometric differential admission with its same displacement quadrance. -/
theorem path_allowance (stage : Stage coordinate depth) :
    stage.path.aggregateAllowance = Norm.Basic.normSq (finish - start) * quarterRadius 9 depth := by
  change (⟨[stage.pullback.model]⟩ : PathModel).aggregateAllowance = _
  rw [PathModel.singleton_aggregateAllowance, stage.pullback.weightedAllowance_eq,
    Norm.Basic.normSq_eq_canonical]

/-- Constant Gaussian Horner evaluation reads the original embedded coefficient. -/
private theorem eval_constant (value : Rational) (point : Basic.Canonical) :
    GaussianEvaluation.eval (Ascending.Rational.Basic.constant value) point =
      Scale.scale value 1 := by
  change Scale.scale value 1 + point * 0 = _
  rw [Basic.mul_zero, Basic.add_zero]

/-- The original Cayley denominator table reads one minus the square of its argument. -/
private theorem oneMinusSquare_eval (point : Basic.Canonical) :
    GaussianEvaluation.eval Local.Polynomial.oneMinusSquare point = 1 - point ^ 2 := by
  rw [Local.Polynomial.oneMinusSquare, GaussianEvaluation.eval_add,
    GaussianEvaluation.eval_monomial]
  change GaussianEvaluation.eval (Ascending.Rational.Basic.constant 1) point + _ = _
  rw [eval_constant]
  apply Basic.ext <;>
    simp only [Scale.scale_re, Scale.scale_im, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.one_re, Basic.one_im] <;> ring1

/-- The retained actual derivative obeys the finite geometric recurrence remainder identity. -/
theorem derivative_remainder (stage : Stage coordinate depth) (point : Basic.Canonical) :
    (1 - point ^ 2) * stage.derivative.eval point =
      2 - Scale.scale 2 (point ^ (2 * depth + 2)) := by
  have recurrence := GaussianEvaluation.eval_eq_of_coefficientwise
    (Local.Polynomial.oneMinusSquare_mul_evenGeometric depth) point
  rw [GaussianEvaluation.eval_mul, oneMinusSquare_eval,
    GaussianEvaluation.eval_add, eval_constant,
    GaussianEvaluation.eval_monomial] at recurrence
  rw [stage.derivative_eval]
  exact recurrence.trans (by
    apply Basic.ext <;>
      simp only [Scale.scale_re, Scale.scale_im, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im, Basic.one_re, Basic.one_im,
        show (2 : Basic.Canonical).re = (2 : Rational) by decide,
        show (2 : Basic.Canonical).im = (0 : Rational) by decide] <;> ring1)

/-- The reduced source disk excludes the actual differential denominator. -/
theorem differential_denominator {point : Basic.Canonical} (bound : Norm.Basic.normSq point ≤ 1 / 9) :
    1 - point ^ 2 ≠ 0 := by
  have squareBound := Horner.Sample.squaredArgument_bound bound
  rw [Horner.Sample.squaredArgument_eq, ← pow_two] at squareBound
  exact Geometry.Projective.Homography.Cayley.Bounds.one_sub_ne_zero squareBound

/-- The difference from the exact Cayley differential is its checked finite recurrence remainder. -/
theorem derivative_error (stage : Stage coordinate depth) {point : Basic.Canonical}
    (bound : Norm.Basic.normSq point ≤ 1 / 9) :
    stage.derivative.eval point - 2 / (1 - point ^ 2) =
      Scale.scale (-2) (point ^ (2 * depth + 2)) / (1 - point ^ 2) := by
  have nonzero := differential_denominator bound
  apply Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (1 - point ^ 2) * stage.derivative.eval point -
        (2 / (1 - point ^ 2)) * (1 - point ^ 2) := by ring1
    _ = _ := by rw [stage.derivative_remainder point,
      Division.gaussian_div_mul_cancel _ _ nonzero]
    _ = Scale.scale (-2) (point ^ (2 * depth + 2)) := by
      apply Basic.ext <;>
        simp only [Scale.scale_re, Scale.scale_im, Basic.sub_re, Basic.sub_im] <;> ring1
    _ = _ := (Division.gaussian_div_mul_cancel _ _ nonzero).symm

/-- The actual source derivative approaches the Cayley differential with a finite geometric admission.

Every depth uses its own actual coefficient derivative. The squared error
is at most nine times its quarter power, on the original guarded source disk.
No infinite series or assigned integral is used. -/
theorem derivative_error_le (stage : Stage coordinate depth) {point : Basic.Canonical}
    (bound : Norm.Basic.normSq point ≤ 1 / 9) :
    Norm.Basic.normSq (stage.derivative.eval point - 2 / (1 - point ^ 2)) ≤ quarterRadius 9 depth := by
  have squareBound := Horner.Sample.squaredArgument_bound bound
  rw [Horner.Sample.squaredArgument_eq, ← pow_two] at squareBound
  have lower := Geometry.Projective.Homography.Cayley.Bounds.one_sub_normSq_lower squareBound
  have positive : 0 < Norm.Basic.normSq (1 - point ^ 2) :=
    (show (0 : Rational) < 4 / 9 by decide).trans_le lower
  have powerNonnegative := Arithmetic.pow_nonneg_direct (Norm.Basic.normSq_nonneg point) (2 * depth + 2)
  have numeratorBound :
      4 * Norm.Basic.normSq point ^ (2 * depth + 2) ≤
        (9 * Norm.Basic.normSq point ^ (2 * depth + 2)) * Norm.Basic.normSq (1 - point ^ 2) := by
    calc
      _ = (9 * (4 / 9 : Rational)) * Norm.Basic.normSq point ^ (2 * depth + 2) := by
        rw [show (9 * (4 / 9 : Rational)) = 4 by decide]
      _ = (9 * Norm.Basic.normSq point ^ (2 * depth + 2)) * (4 / 9 : Rational) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
        (Arithmetic.mul_nonneg_direct (by decide) powerNonnegative)
  have quotientBound :
      Norm.Basic.normSq (stage.derivative.eval point - 2 / (1 - point ^ 2)) ≤
        9 * Norm.Basic.normSq point ^ (2 * depth + 2) := by
    rw [stage.derivative_error bound, Field.normSq_div _ _ (differential_denominator bound),
      Scale.normSq_scale, Power.normSq_pow, show ((-2 : Rational) ^ 2) = 4 by decide]
    exact (Data.Rat.Fraction.Order.Field.div_le_iff_pos positive).mpr numeratorBound
  have argumentBound : Norm.Basic.normSq point ≤ (1 / 4 : Rational) :=
    bound.trans (by decide)
  have powerBound := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg point) argumentBound (2 * depth + 2)
  calc
    _ ≤ 9 * Norm.Basic.normSq point ^ (2 * depth + 2) := quotientBound
    _ ≤ 9 * (1 / 4 : Rational) ^ (2 * depth + 2) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct powerBound (by decide)
    _ = quarterRadius 9 (2 * depth + 2) :=
      (quarterRadius_eq_mul_pow _ _).symm
    _ ≤ quarterRadius 9 depth :=
      quarterRadius_antitone (by decide) (by omega0)

/-- Every point of the actual original source cell has its original guarded Cayley differential admission.

The common endpoint disk bounds extend constructively along the retained
coordinate segment. The same original composed coefficient table is then
compared with the Cayley differential at that actual segment point, using
the exact allowance retained by the original cell. -/
theorem cell_differential_error_le (stage : Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq
      (Ascending.Gaussian.Evaluation.eval stage.pullback.model.polynomial (Cast.Path.ofCoordinate parameter) -
        2 / (1 - (Geometry.Rational.Affine.line start (finish - start) parameter) ^ 2)) ≤
      stage.pullback.model.localAllowance := by
  rw [stage.pullback.eval_local, stage.pullback.allowance_eq]
  exact stage.derivative_error_le (Geometry.Rational.Affine.normSq_line_le startBound finishBound lower upper)

/-- The actual source cell pays the physical differential error after its original displacement is applied.

Both endpoint disks control the whole retained segment. Multiplication by
its same displacement converts the local source remainder into the exact
weighted allowance already stored by the original cell. -/
theorem weighted_cell_differential_error_le (stage : Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq
      (stage.pullback.model.displacement *
        Ascending.Gaussian.Evaluation.eval stage.pullback.model.polynomial (Cast.Path.ofCoordinate parameter) -
        (finish - start) *
          (2 / (1 - (Geometry.Rational.Affine.line start (finish - start) parameter) ^ 2))) ≤
      stage.pullback.model.weightedAllowance := by
  rw [stage.pullback.displacement_eq, coordinate.displacement_eq]
  have factor (value kernel : Basic.Canonical) :
      (finish - start) * value - (finish - start) * kernel = (finish - start) * (value - kernel) := by ring1
  rw [factor, Norm.Basic.normSq_mul, stage.pullback.weightedAllowance_eq,
    ← Norm.Basic.normSq_eq_canonical]
  have localBound := stage.cell_differential_error_le startBound finishBound parameter lower upper
  rw [stage.pullback.allowance_eq] at localBound
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct localBound (Norm.Basic.normSq_nonneg _)

end Stage

/-- The original finite Horner samples with their retained source-disk movement certificate. -/
@[expose] def source (point : Basic.Canonical) (bound : Norm.Basic.normSq point ≤ 1 / 9) :
    GeometricApproximation where
  sample := Horner.Sample.sample point
  errorScale := 5
  errorScale_nonneg := by decide
  later_close := by
    intro earlier later order
    rw [quarterRadius_eq_mul_pow]
    exact Horner.Sample.sample_later_close bound order
  centerBound := 1
  centerBound_nonneg := by decide
  sample_bounded := Horner.Sample.sample_bounded_one bound

/-- The actual original local source at a retained zero argument is operationally exact zero. -/
def source_zero {point : Basic.Canonical} (bound : Norm.Basic.normSq point ≤ 1 / 9) (zero : point = 0) :
    Equivalence.NamedEquivalent (geometricNamed (source point bound)).name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
  have samples := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (source point bound).toApproximation (GeometricApproximation.exact 0).toApproximation
      (by
        intro depth
        change Horner.Sample.sample point depth = 0
        rw [zero, Horner.Sample.sample_eq, Horner.Sample.outputFactor_eq, Basic.mul_zero, Basic.zero_mul]))
  exact samples.trans Geometric.Coherent.Comparison.geometricZero_equivalent_exact

/-- Construct the original refinement program from the supplied retained source stages.

The program consumes their exact original pullback cells. Its movement and
center bounds are transported from the actual original Horner endpoint
samples using the proved polynomial primitive identity. -/
@[expose] def program {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9) :
    RefinementProgram :=
  let increment := (source finish finishBound).sub (source start startBound)
  { model := fun depth => (stages depth).path
    errorScale := increment.errorScale
    errorScale_nonneg := increment.errorScale_nonneg
    modelAllowance_le := by
      intro depth
      rw [(stages depth).path_allowance]
      have displacementBound : Norm.Basic.normSq (finish - start) ≤ 4 / 9 := by
        calc
          _ ≤ 2 * (Norm.Basic.normSq finish + Norm.Basic.normSq start) := Norm.Bounds.normSq_sub_le_two _ _
          _ ≤ 2 * ((1 / 9 : Rational) + 1 / 9) :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct
              (Arithmetic.add_le_add_direct finishBound startBound) (by decide)
          _ = _ := by decide
      have weighted : Norm.Basic.normSq (finish - start) * 9 ≤ increment.errorScale := by
        change Norm.Basic.normSq (finish - start) * 9 ≤ 2 * (5 + 5)
        exact (Arithmetic.mul_le_mul_of_nonneg_right_direct displacementBound (by decide)).trans (by decide)
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      calc
        _ = (Norm.Basic.normSq (finish - start) * 9) * (1 / 4 : Rational) ^ depth := by ring1
        _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct weighted
          (Arithmetic.pow_nonneg_direct (by decide) depth)
    later_close := by
      intro earlier later order
      rw [(stages later).path_integralSample, (stages earlier).path_integralSample,
        ← Norm.Basic.normSq_eq_canonical]
      exact increment.later_close order
    centerBound := increment.centerBound
    centerBound_nonneg := increment.centerBound_nonneg
    sample_bounded := by
      intro depth
      rw [(stages depth).path_integralSample, ← Norm.Basic.normSq_eq_canonical]
      exact increment.sample_bounded depth }

/-- The source program consumes the exact supplied source-stage cell at the requested depth. -/
theorem program_model {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9)
    (depth : Nat) : (program stages startBound finishBound).model depth = (stages depth).path := rfl

/-- The retained original source-stage programme admits its actual displaced Cayley differential.

The endpoint disk bounds control the whole supplied coordinate segment.
At every depth the original singleton pullback cell and its genuine
weighted differential estimate pay the admission without constructing a
new model, cell, primitive or source programme.
-/
theorem program_admitted {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9) :
    (program stages startBound finishBound).Admits (fun time =>
      (finish - start) * (2 / (1 - (Geometry.Rational.Affine.line start (finish - start) time) ^ 2))) := by
  intro depth
  refine ⟨(stages depth).pullback.model, rfl, ?_⟩
  intro time lower upper
  exact (stages depth).weighted_cell_differential_error_le startBound finishBound time lower upper

/-- The genuine source-program sample is the actual original Horner primitive increment. -/
theorem program_integralSample {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9)
    (depth : Nat) : ((program stages startBound finishBound).model depth).integralSample =
      Horner.Sample.sample finish depth - Horner.Sample.sample start depth :=
  (stages depth).path_integralSample

/-- Derive an original primitive edge for the actual source-program increment.

Both endpoint names are generated from the original Horner samples. The
original program is retained, and its operational endpoint comparison is
derived from its actual finite polynomial integrals. -/
def primitiveEdge {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9) :
    Integration.Path.Primitive.PrimitiveEdge
      (geometricNamed (source start startBound))
      (geometricNamed (source finish finishBound)) :=
  Integration.Path.Primitive.PrimitiveEdge.ofSampleComparison
    (source start startBound) (source finish finishBound) (program stages startBound finishBound) 0 (by decide)
    (by
      intro depth
      rw [program_integralSample]
      change Norm.Basic.normSq ((Horner.Sample.sample finish depth - Horner.Sample.sample start depth) -
        (Horner.Sample.sample finish depth - Horner.Sample.sample start depth)) ≤ quarterRadius 0 depth
      rw [Basic.sub_self, Norm.Basic.normSq_zero]
      exact quarterRadius_nonneg (by decide) depth)

/-- The primitive-edge construction adopts the same original source-stage integration program. -/
theorem primitiveEdge_program {start finish : Basic.Canonical} {coordinate : Spatial.Coordinate start finish}
    (stages : ∀ depth, Stage coordinate depth)
    (startBound : Norm.Basic.normSq start ≤ 1 / 9) (finishBound : Norm.Basic.normSq finish ≤ 1 / 9) :
    (primitiveEdge stages startBound finishBound).program = program stages startBound finishBound :=
  Integration.Path.Primitive.PrimitiveEdge.ofSampleComparison_program _ _ _ _ _ _

/-- Identify a supplied original zero-start primitive output with its retained local source.

The actual program, original source stages, endpoint source, output,
geometric observation and completed controller remain supplied caches.
Finite polynomial FTC gives their same-depth samples; no program or
observation constructor is executed by this adoption operation.
-/
def output_equivalent_source_ofObservations {finish : Basic.Canonical}
    {coordinate : Spatial.Coordinate 0 finish} (stages : ∀ depth, Stage coordinate depth)
    (finishBound : Norm.Basic.normSq finish ≤ 1 / 9) (actual : RefinementProgram)
    (actualOriginal : actual = program stages (by decide) finishBound)
    (endpoint : GeometricApproximation) (endpointOriginal : endpoint = source finish finishBound)
    (output : Name.Coherent.CoherentNamed) (geometric : GeometricApproximation)
    (outputOriginal : output = actual.output) (geometricOriginal : geometric = actual.geometric)
    (comparison : Equivalence.NamedEquivalent output.name (geometricNamed geometric).name)
    (_comparisonOriginal : comparison = Integration.Program.Comparison.output_equivalent_geometric_ofObservations
      actual output geometric outputOriginal geometricOriginal) :
    Equivalence.NamedEquivalent output.name (geometricNamed endpoint).name := by
  have samples (depth : Nat) : geometric.sample depth = endpoint.sample depth := by
    have original := congrArg (fun value : RefinementProgram => (value.model depth).integralSample) actualOriginal
    have primitive := original.trans (program_integralSample stages (by decide) finishBound depth)
    have initial : Horner.Sample.sample (0 : Basic.Canonical) depth = 0 := by
      rewrite [Horner.Sample.sample_eq, Horner.Sample.outputFactor_eq, Basic.mul_zero, Basic.zero_mul]
      rfl
    rewrite [initial, Basic.sub_zero] at primitive
    have endpointSample := congrArg (fun value : GeometricApproximation => value.sample depth) endpointOriginal
    rewrite [geometricOriginal, RefinementProgram.geometric_sample]
    exact primitive.trans endpointSample.symm
  exact comparison.trans (Operational.Named.ScaledInverseCertificate.geometricNamed_equivalent_of_samples
    geometric endpoint samples)

end Purelib.Approximation.Gaussian.Logarithm.Local.Primitive

end
