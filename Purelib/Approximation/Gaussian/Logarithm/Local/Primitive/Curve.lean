module

public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
public import Purelib.Integration.Program.Gaussian.Presentation
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Polynomial pullbacks of original logarithm source stages

An original source stage retains its logarithm polynomial and derivative,
while its spatial pullback concerns the original affine reduced segment.
The realization here instead retains their actual polynomial compositions
with a supplied reduced curve. Its unit spatial cell consumes the genuine
chain derivative. Finite polynomial FTC identifies its samples with the
original program; the guarded curve and its derivative pay its differential
allowance. No logarithm, integration carrier or anchored endpoint is replaced.
-/

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.Curve

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Geometric.QuarterRadius

set_option genInjectivity false in
/-- The actual composed source value, chain derivative and original unit integration cell.

The supplied original source stage, reduced polynomial and derivative cache
remain indices. Unlike the original affine stage, this realization owns
their nonlinear compositions and shares the resulting derivative with one
original spatial pullback on the supplied unit coordinate cache.
-/
structure Stage {start finish : Canonical} {coordinate : Spatial.Coordinate start finish}
    {depth : Nat} (original : Primitive.Stage coordinate depth)
    (reduced reducedDerivative : DensePolynomial Canonical)
    (unit : Spatial.Coordinate 0 1) (derivativeBound : Rational) where
  /-- The actual composition of the retained source value with the reduced curve. -/
  value : DensePolynomial Canonical
  /-- The value cache adopts the same original source table and supplied curve. -/
  value_eq : value = Composition.compose original.value reduced
  /-- The retained composed source derivative times the supplied reduced derivative. -/
  derivative : DensePolynomial Canonical
  /-- The derivative cache retains both original chain factors. -/
  derivative_eq : derivative = Composition.compose original.derivative reduced * reducedDerivative
  /-- The original unit cell consumes that same chain derivative and its paid allowance. -/
  pullback : Spatial.Pullback unit derivative (quarterRadius (9 * derivativeBound) depth)

constructive_injectivity Stage

namespace Stage

variable {start finish : Canonical} {coordinate : Spatial.Coordinate start finish} {depth : Nat}
    {original : Primitive.Stage coordinate depth} {reduced reducedDerivative : DensePolynomial Canonical}
    {unit : Spatial.Coordinate 0 1} {derivativeBound : Rational}

/-- Compose the supplied original stage once and retain its actual chain derivative in one unit cell. -/
@[expose] def build (original : Primitive.Stage coordinate depth)
    (reduced reducedDerivative : DensePolynomial Canonical) (unit : Spatial.Coordinate 0 1)
    (derivativeBound : Rational) (nonnegative : 0 ≤ derivativeBound) :
    Stage original reduced reducedDerivative unit derivativeBound :=
  let value := Composition.compose original.value reduced
  let derivative := Composition.compose original.derivative reduced * reducedDerivative
  ⟨value, rfl, derivative, rfl, Spatial.Pullback.build unit derivative
    (quarterRadius (9 * derivativeBound) depth)
    (quarterRadius_nonneg (Arithmetic.mul_nonneg_direct (by decide) nonnegative) depth)⟩

/-- The actual coefficient derivative of the retained composed value is its retained chain derivative. -/
theorem derivative_value (stage : Stage original reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced) (point : Canonical) :
    (Dense.Gaussian.GCD.derivative stage.value).eval point = stage.derivative.eval point := by
  rw [stage.value_eq, stage.derivative_eq, Dense.Basic.DensePolynomial.eval_mul,
    Composition.eval_compose]
  exact (Composition.derivative_compose original.value reduced point).trans
    (congrArg₂ (fun left right : Canonical => left * right)
      (congrArg (fun polynomial => polynomial.eval (reduced.eval point)) original.derivative_eq.symm)
      (congrArg (fun polynomial => polynomial.eval point) derivative_eq.symm))

/-- Finite FTC gives the actual composed cell's endpoint sample from its genuine chain derivative. -/
theorem integralSample (stage : Stage original reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish) :
    stage.pullback.model.integralSample = original.pullback.model.integralSample := by
  rw [stage.pullback.integralSample_primitive stage.value (stage.derivative_value derivative_eq),
    stage.value_eq, Composition.eval_compose, Composition.eval_compose, first, last,
    original.value_eval, original.value_eval]
  exact original.integralSample.symm

/-- The nonlinear model retains the same original unit cell as its sole ordered occurrence. -/
@[expose] def path (stage : Stage original reduced reducedDerivative unit derivativeBound) : PathModel :=
  ⟨[stage.pullback.model]⟩

/-- The actual nonlinear singleton sample equals the retained original source-stage sample by FTC. -/
theorem path_integralSample (stage : Stage original reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish) :
    stage.path.integralSample = original.path.integralSample := by
  change (⟨[stage.pullback.model]⟩ : PathModel).integralSample = original.path.integralSample
  rw [PathModel.singleton_integralSample, Primitive.Stage.path, PathModel.singleton_integralSample]
  exact stage.integralSample derivative_eq first last

/-- The actual unit cell's allowance is exactly the source remainder scale times the retained derivative bound. -/
theorem weightedAllowance (stage : Stage original reduced reducedDerivative unit derivativeBound) :
    stage.pullback.model.weightedAllowance = quarterRadius (9 * derivativeBound) depth := by
  rw [stage.pullback.weightedAllowance_eq]
  rw [Basic.sub_zero, Canonical.normSq_one, Rat.Fraction.Field.one_mul]

/-- The singleton nonlinear path pays the same exact retained derivative allowance. -/
theorem path_allowance (stage : Stage original reduced reducedDerivative unit derivativeBound) :
    stage.path.aggregateAllowance = quarterRadius (9 * derivativeBound) depth := by
  change (⟨[stage.pullback.model]⟩ : PathModel).aggregateAllowance = _
  exact (PathModel.singleton_aggregateAllowance stage.pullback.model).trans stage.weightedAllowance

/-- The genuine chain derivative admits the Cayley differential on a guarded reduced point.

The supplied reduced derivative bound pays the squared product error. Both
factors are evaluated from the original retained polynomial caches at the
same point; the logarithm source remainder is the original finite recurrence.
-/
theorem differential_error_le (stage : Stage original reduced reducedDerivative unit derivativeBound)
    (point : Canonical) (guard : Norm.Basic.normSq (reduced.eval point) ≤ 1 / 9)
    (bound : Norm.Basic.normSq (reducedDerivative.eval point) ≤ derivativeBound) :
    Norm.Basic.normSq (stage.derivative.eval point -
      (2 / (1 - (reduced.eval point) ^ 2)) * reducedDerivative.eval point) ≤
        quarterRadius (9 * derivativeBound) depth := by
  rw [stage.derivative_eq, Dense.Basic.DensePolynomial.eval_mul, Composition.eval_compose]
  have factor : original.derivative.eval (reduced.eval point) * reducedDerivative.eval point -
      (2 / (1 - (reduced.eval point) ^ 2)) * reducedDerivative.eval point =
      (original.derivative.eval (reduced.eval point) - 2 / (1 - (reduced.eval point) ^ 2)) *
        reducedDerivative.eval point := by ring1
  rw [factor, Norm.Basic.normSq_mul]
  calc
    _ ≤ quarterRadius 9 depth * derivativeBound :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (original.derivative_error_le guard)
        (Norm.Basic.normSq_nonneg _)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct bound (quarterRadius_nonneg (by decide) depth))
    _ = _ := by rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1

/-- The actual original unit cell reads the same retained chain derivative without an extra parameter change. -/
theorem cell_value (stage : Stage original reduced reducedDerivative unit derivativeBound) (point : Canonical) :
    stage.pullback.model.displacement *
      Ascending.Gaussian.Evaluation.eval stage.pullback.model.polynomial point = stage.derivative.eval point := by
  rw [stage.pullback.displacement_eq, unit.displacement_eq, stage.pullback.eval_local]
  rw [Basic.sub_zero, Basic.mul_one, Basic.zero_add, Basic.one_mul]

end Stage

variable {start finish : Canonical} {coordinate : Spatial.Coordinate start finish}
    {reduced reducedDerivative : DensePolynomial Canonical} {unit : Spatial.Coordinate 0 1}
    {derivativeBound : Rational}

/-- The retained nonlinear family has exactly the original supplied program's samples, by polynomial FTC. -/
theorem samples (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish)
    (program : RefinementProgram)
    (original_samples : ∀ depth, (original depth).path.integralSample = (program.model depth).integralSample)
    (depth : Nat) : (stages depth).path.integralSample = (program.model depth).integralSample :=
  ((stages depth).path_integralSample derivative_eq first last).trans (original_samples depth)

/-- Replace a supplied original program's cells with genuine nonlinear source pullbacks.

The original movement, center and endpoint samples are retained. The enlarged
scale pays the actual reduced derivative bound, and finite FTC supplies the
sample equalities needed by the original model-replacement constructor.
-/
@[expose] def program (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish)
    (old : RefinementProgram) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (old.model depth).integralSample) :
    RefinementProgram :=
  let scale := old.errorScale + 9 * derivativeBound
  let enlarged := old.withLargerErrorScale scale
    (by
      have bound := Arithmetic.add_le_add_direct old.errorScale_nonneg
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 9) nonnegative)
      change 0 + 0 ≤ _ at bound
      exact bound)
    (by
      have bound := Arithmetic.add_le_add_direct (Rat.Fraction.Order.Basic.le_refl old.errorScale)
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 9) nonnegative)
      have zero : old.errorScale + 0 = old.errorScale := by ring1
      rw [zero] at bound
      exact bound)
  enlarged.withModels (fun depth => (stages depth).path)
    (samples original stages derivative_eq first last old original_samples)
    (by
      intro depth
      rw [(stages depth).path_allowance]
      apply quarterRadius_scale_mono
      have bound := Arithmetic.add_le_add_direct old.errorScale_nonneg
        (Rat.Fraction.Order.Basic.le_refl (9 * derivativeBound))
      rw [Rat.Fraction.Field.zero_add] at bound
      exact bound)

/-- A nonlinear source program retains each supplied actual composed cell literally. -/
theorem program_model (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish)
    (old : RefinementProgram) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (old.model depth).integralSample)
    (depth : Nat) : (program original stages derivative_eq first last old nonnegative original_samples).model depth =
      (stages depth).path := rfl

/-- The actual nonlinear source program reads exactly the retained original program's finite FTC samples. -/
theorem program_integralSample (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish)
    (old : RefinementProgram) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (old.model depth).integralSample)
    (depth : Nat) :
    ((program original stages derivative_eq first last old nonnegative original_samples).model depth).integralSample =
      (old.model depth).integralSample :=
  samples original stages derivative_eq first last old original_samples depth

/-- The actual nonlinear source program has the original supplied program's operational output.

This comparison adopts the supplied transformed program through its
proof-only constructor equation. Finite FTC supplies the sample equalities;
no program is rebuilt, and both original owners remain retained.
-/
def program_output_equivalent (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish)
    (old : RefinementProgram) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (old.model depth).integralSample)
    (transformed : RefinementProgram)
    (transformed_eq : transformed = program original stages derivative_eq first last old nonnegative original_samples) :
    Equivalence.NamedEquivalent transformed.output.name old.output.name :=
  Integration.Program.Comparison.refinementProgram_output_equivalent_of_samples_eq transformed old (by
    cases transformed_eq
    exact program_integralSample original stages derivative_eq first last old nonnegative original_samples)

/-- Adopt the nonlinear program at the same original anchored primitive endpoints.

The operational output comparison follows from the proved equality of the
actual FTC samples. Only the program changes; both nominal endpoint owners
and the supplied original edge's source meaning are retained.
-/
@[expose] def primitiveEdge {left right : CoherentNamed} (edge : PrimitiveEdge left right)
    (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (edge.program.model depth).integralSample) :
    PrimitiveEdge left right :=
  let transformed := program original stages derivative_eq first last edge.program nonnegative original_samples
  ⟨transformed, (program_output_equivalent original stages derivative_eq first last edge.program nonnegative
    original_samples transformed rfl).trans edge.integral_eq_difference⟩

/-- Endpoint-preserving polynomial pullback retains the actual transformed program. -/
theorem primitiveEdge_program {left right : CoherentNamed} (edge : PrimitiveEdge left right)
    (original : ∀ depth, Primitive.Stage coordinate depth)
    (stages : ∀ depth, Stage (original depth) reduced reducedDerivative unit derivativeBound)
    (derivative_eq : reducedDerivative = Dense.Derivative.derivative reduced)
    (first : reduced.eval 0 = start) (last : reduced.eval 1 = finish) (nonnegative : 0 ≤ derivativeBound)
    (original_samples : ∀ depth, (original depth).path.integralSample = (edge.program.model depth).integralSample) :
    (primitiveEdge edge original stages derivative_eq first last nonnegative original_samples).program =
      program original stages derivative_eq first last edge.program nonnegative original_samples := rfl

end Purelib.Approximation.Gaussian.Logarithm.Local.Primitive.Curve

end
