module

public import Purelib.Curves.Legendre.Periods.Jets.Models
public import Purelib.Data.Cached
public import Purelib.Curves.Legendre.Periods.Jets.Specification.Table
public import Purelib.Riemann.Normalization.InverseRootPrimitive
import Purelib.Polynomial.Dense.Gaussian.Evaluation
public import Purelib.Riemann.Normalization.ContinuedInverseRoot
public import Purelib.Riemann.Normalization.InverseModelRemainderBounds
public import Purelib.Riemann.Readings.SeededPrimitiveBounds
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original regular-chart sources for synchronized Legendre differential models

A regular chart retains one original continued inverse-root owner. Its
shared derivative and residual caches construct the numerical defect
budgets for both connection rows and the scalar equation. A finite request
selects one original Newton stage before constructing the same six
polynomial coefficient channels and all three residual tables.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source

open Purelib
open Purelib.Data (Cached)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Normalization
open ContinuedInverseRoot (ContinuedNeighborhood)
open InverseModelDerivativeBounds (DerivativeBounds)
open InverseModelDifferentialResidual (DifferentialResidualBounds)
open InverseModelPrimitiveBounds (PrimitiveDerivativeBounds)
open InverseModelPrimitiveResidual (PrimitiveResidualBounds)
open InverseModelRemainderBounds (RemainderBounds)
open Purelib.Riemann.Comparison.PrimitiveEdgeComparison (RegionClearance)
open Purelib.Riemann.Readings
open Purelib.Curves.Legendre.PicardFuchs
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric

set_option genInjectivity false in
/-- Cached reduction and source-derived defect budgets for one original Legendre connection row. -/
structure ConnectionRowBudget {parameter : Canonical} {box : InverseRootPolynomial.Box}
    {clearance : RegionClearance (Paths.polynomial parameter) box}
    {model : InverseRootPolynomial.Model (Paths.polynomial parameter) box}
    (root : DerivativeBounds clearance model) (residual : DifferentialResidualBounds model)
    (spec : Connection.ConnectionReduction parameter) where
  /-- The retained original connection reduction linked to its canonical row specification. -/
  reduction : Cached spec
  /-- The original primitive's numerator and derivative ceilings. -/
  primitive : PrimitiveDerivativeBounds root reduction.value.primitiveNumerator
  /-- The original primitive's exact cleared coefficient and source-derived mismatch budget. -/
  delta : PrimitiveResidualBounds root residual primitive 0
  /-- The original basis coefficient's source-derived square-residual budget. -/
  remainder : RemainderBounds root reduction.value.basisNumerator

constructive_injectivity ConnectionRowBudget

set_option genInjectivity false in
/-- Cached reduction, weighted discrepancy coefficient and cubic defect budgets for the scalar Picard–Fuchs row. -/
structure ScalarRowBudget {parameter : Canonical} {box : InverseRootPolynomial.Box}
    {clearance : RegionClearance (Paths.polynomial parameter) box}
    {model : InverseRootPolynomial.Model (Paths.polynomial parameter) box}
    (root : DerivativeBounds clearance model) (residual : DifferentialResidualBounds model) where
  /-- The retained original scalar Picard–Fuchs reduction. -/
  reduction : Residual.PicardFuchsReduction parameter
  /-- Exact equality identifying the retained scalar reduction with its canonical construction. -/
  reduction_eq : reduction = Residual.picardFuchsReduction parameter
  /-- The original scalar primitive's numerator and derivative ceilings. -/
  primitive : PrimitiveDerivativeBounds root reduction.primitiveNumerator
  /-- The original scalar primitive's cleared coefficient and source-derived cube mismatch budget. -/
  delta : PrimitiveResidualBounds root residual primitive 2
  /-- The retained weighted coefficient of the scalar cubic square-residual discrepancy. -/
  coefficient : InverseRootPolynomial.Polynomial
  /-- Exact equality identifying the retained weighted scalar discrepancy coefficient. -/
  coefficient_eq : coefficient = Polynomials.basePolynomial.scale (2 * (1 - 2 * parameter))
  /-- The scalar discrepancy's original source-derived cubic remainder budget. -/
  remainder : RemainderBounds root coefficient

constructive_injectivity ScalarRowBudget

set_option genInjectivity false in
/-- The shared regular-chart clearance, derivative and residual caches for all original Legendre differential relations.

The original continued neighborhood and its initial Newton model remain
indexed. Each row retains the original exact reduction and cached source
budgets. The scalar weighted cubic discrepancy uses its original displayed
coefficient, and the common scale pays all three actual relation bounds. -/
structure Cache {parameter : Canonical} {count : Nat}
    (patch : ContinuedNeighborhood (Paths.polynomial parameter) count) where
  /-- The retained original seeded-neighborhood polynomial clearance. -/
  clearance : RegionClearance (Paths.polynomial parameter) patch.base.box
  /-- The clearance is the original source-neighborhood construction. -/
  clearance_eq : clearance = SeededPrimitiveBounds.clearance patch.base
  /-- The shared uniform derivative and inverse-value ceilings on that exact initial source model. -/
  root : DerivativeBounds clearance patch.base.model
  /-- The shared initial differential residual and its finite norm ceiling. -/
  residual : DifferentialResidualBounds patch.base.model
  /-- The first original connection row's retained reduction and defect budgets. -/
  zero : ConnectionRowBudget root residual (Connection.firstConnectionReduction parameter)
  /-- The second original connection row's retained reduction and defect budgets. -/
  one : ConnectionRowBudget root residual (Connection.secondConnectionReduction parameter)
  /-- The original scalar Picard–Fuchs row's retained reduction, discrepancy coefficient and cubic budgets. -/
  scalar : ScalarRowBudget root residual
  /-- The cached common geometric scale for the three original relation defects. -/
  scale : Rational
  /-- The scale is the sum of the actual two connection and one scalar defect budgets. -/
  scale_eq : scale = zero.remainder.connectionScale zero.delta + one.remainder.connectionScale one.delta +
    scalar.remainder.scalarScale scalar.delta

constructive_injectivity Cache

namespace Cache

variable {parameter : Canonical} {count : Nat}
  {patch : ContinuedNeighborhood (Paths.polynomial parameter) count}

/-- Construct all three original relation budgets from one retained continued inverse-root neighborhood.

The shared derivative and differential-residual caches are built once. Each
fixed numerator and discrepancy coefficient is evaluated into one retained
budget, and their computed scales are summed before any Newton request. -/
@[expose] def ofPatch (patch : ContinuedNeighborhood (Paths.polynomial parameter) count) : Cache patch :=
  let clearance := SeededPrimitiveBounds.clearance patch.base
  let root := DerivativeBounds.build clearance patch.base.model
  let residual := DifferentialResidualBounds.build patch.base.model
  let zeroReduction := Cached.of (Connection.firstConnectionReduction parameter)
  let zeroPrimitive := PrimitiveDerivativeBounds.build root zeroReduction.value.primitiveNumerator
  let zeroDelta := PrimitiveResidualBounds.build root residual zeroPrimitive 0
  let zeroRemainder := RemainderBounds.build root zeroReduction.value.basisNumerator
  let zero : ConnectionRowBudget root residual (Connection.firstConnectionReduction parameter) :=
    ⟨zeroReduction, zeroPrimitive, zeroDelta, zeroRemainder⟩
  let oneReduction := Cached.of (Connection.secondConnectionReduction parameter)
  let onePrimitive := PrimitiveDerivativeBounds.build root oneReduction.value.primitiveNumerator
  let oneDelta := PrimitiveResidualBounds.build root residual onePrimitive 0
  let oneRemainder := RemainderBounds.build root oneReduction.value.basisNumerator
  let one : ConnectionRowBudget root residual (Connection.secondConnectionReduction parameter) :=
    ⟨oneReduction, onePrimitive, oneDelta, oneRemainder⟩
  let scalarReduction := Residual.picardFuchsReduction parameter
  let scalarPrimitive := PrimitiveDerivativeBounds.build root scalarReduction.primitiveNumerator
  let scalarDelta := PrimitiveResidualBounds.build root residual scalarPrimitive 2
  let scalarCoefficient := Polynomials.basePolynomial.scale (2 * (1 - 2 * parameter))
  let scalarRemainder := RemainderBounds.build root scalarCoefficient
  let scalar : ScalarRowBudget root residual :=
    ⟨scalarReduction, rfl, scalarPrimitive, scalarDelta, scalarCoefficient, rfl, scalarRemainder⟩
  let scale := zero.remainder.connectionScale zero.delta + one.remainder.connectionScale one.delta +
    scalar.remainder.scalarScale scalar.delta
  ⟨clearance, rfl, root, residual, zero, one, scalar, scale, rfl⟩

/-- The original common relation-defect scale is nonnegative. -/
theorem scale_nonnegative (cache : Cache patch) : 0 ≤ cache.scale := by
  rewrite [cache.scale_eq]
  exact add_nonneg (add_nonneg (cache.zero.remainder.connectionScale_nonnegative cache.zero.delta)
    (cache.one.remainder.connectionScale_nonnegative cache.one.delta))
    (cache.scalar.remainder.scalarScale_nonnegative cache.scalar.delta)

/-- The first original connection defect scale is paid by the retained common scale. -/
theorem zeroScale_le (cache : Cache patch) :
    cache.zero.remainder.connectionScale cache.zero.delta ≤ cache.scale := by
  rewrite [cache.scale_eq]
  exact (le_add_of_nonneg_right (cache.one.remainder.connectionScale_nonnegative cache.one.delta)).trans
    (le_add_of_nonneg_right (cache.scalar.remainder.scalarScale_nonnegative cache.scalar.delta))

/-- The second original connection defect scale is paid by the retained common scale. -/
theorem oneScale_le (cache : Cache patch) :
    cache.one.remainder.connectionScale cache.one.delta ≤ cache.scale := by
  rewrite [cache.scale_eq]
  exact (le_add_of_nonneg_left (cache.zero.remainder.connectionScale_nonnegative cache.zero.delta)).trans
    (le_add_of_nonneg_right (cache.scalar.remainder.scalarScale_nonnegative cache.scalar.delta))

/-- The original scalar defect scale is paid by the same retained common scale. -/
theorem scalarScale_le (cache : Cache patch) :
    cache.scalar.remainder.scalarScale cache.scalar.delta ≤ cache.scale := by
  rewrite [cache.scale_eq]
  exact le_add_of_nonneg_left (add_nonneg
    (cache.zero.remainder.connectionScale_nonnegative cache.zero.delta)
    (cache.one.remainder.connectionScale_nonnegative cache.one.delta))

end Cache

set_option genInjectivity false in
/-- A retained finite common Newton request and the original model tables constructed at that actual selected stage.

The request uses the computed shared relation-defect budget. Only after
selecting its successful finite stage does the constructor refine the
original neighborhood model and cache the six channels and three rows. -/
structure Request {parameter : Canonical} {count : Nat}
    {patch : ContinuedNeighborhood (Paths.polynomial parameter) count}
    (cache : Cache patch) (current : Nat) (target : Rational) where
  /-- The original successful finite selection from the cached common source scale. -/
  selection : Search.Selection cache.scale current target
  /-- The one original Newton model computed at the selected common stage. -/
  model : InverseRootPolynomial.Model (Paths.polynomial parameter) patch.base.box
  /-- The retained model is the selected refinement of the same original neighborhood model. -/
  model_eq : model = patch.base.refine selection.stage
  /-- All six original polynomial channels and primitives share that one retained model. -/
  models : Models.Shared model
  /-- The three residual coefficient caches consume those same original channel caches. -/
  rows : Models.Rows models

constructive_injectivity Request

namespace Cache

/-- Choose one sufficient finite original Newton stage, then compute and retain all six channels and three rows once. -/
@[expose] def request {parameter : Canonical} {count : Nat}
    {patch : ContinuedNeighborhood (Paths.polynomial parameter) count}
    (cache : Cache patch) (current : Nat) (target : Rational) (positive : 0 < target) : Request cache current target :=
  let selection := Search.Selection.build cache.scale cache.scale_nonnegative current target positive
  let model := patch.base.refine selection.stage
  let models := Models.Shared.build model
  let rows := Models.Rows.build models
  ⟨selection, model, rfl, models, rows⟩

end Cache
namespace Request

open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian
open Basic.DensePolynomial
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open InverseModelPrimitiveResidual (primitiveMismatch)

variable {parameter : Canonical} {count current : Nat} {target : Rational}
  {patch : ContinuedNeighborhood (Paths.polynomial parameter) count} {cache : Cache patch}

/-- The selected original six-form coefficient reads its own scaled numerator and actual model's odd power.

The readback consumes the six retained Shared fields and their existing
pointwise laws. It preserves the original form order, numerator, scale and
pair count; it asserts no coefficient equality from semantic coincidence.
-/
theorem coefficient_eval (request : Request cache current target) (channel : Fin 6) (point : Canonical) :
    (request.models.coefficient channel).eval point =
      match (Specification.Table.forms parameter channel).denominatorPairs with
      | 0 => ((Specification.Table.forms parameter channel).numerator.scale
          (Specification.Table.forms parameter channel).scale).eval point * request.model.value.eval point
      | remaining + 1 => ((Specification.Table.forms parameter channel).numerator.scale
          (Specification.Table.forms parameter channel).scale).eval point *
            request.model.value.eval point ^ (2 * (remaining + 1) + 1) := by
  refine Fin.cases ?_ ?_ channel
  · change request.models.valueZero.value.eval point = _
    rewrite [request.models.valueZero_eval]
    change _ = (Gaussian.Basic.constantOnePolynomial.scale 1).eval point * request.model.value.eval point
    rewrite [eval_scale, Gaussian.Evaluation.constantOnePolynomial_eval]
    ring1
  · intro channel
    refine Fin.cases ?_ ?_ channel
    · change request.models.valueOne.value.eval point = _
      rewrite [request.models.valueOne_eval]
      change _ = (Gaussian.Basic.coordinatePolynomial.scale 1).eval point * request.model.value.eval point
      rewrite [eval_scale, Gaussian.Evaluation.coordinatePolynomial_eval]
      ring1
    · intro channel
      refine Fin.cases ?_ ?_ channel
      · change request.models.firstZero.value.eval point = _
        rewrite [request.models.firstZero_eval]
        change _ = (Polynomials.basePolynomial.scale InverseRootPolynomial.half).eval point *
          request.model.value.eval point ^ 3
        rewrite [eval_scale]
        ring1
      · intro channel
        refine Fin.cases ?_ ?_ channel
        · change request.models.firstOne.value.eval point = _
          rewrite [request.models.firstOne_eval]
          change _ = (Polynomials.weightedBasePolynomial.scale InverseRootPolynomial.half).eval point *
            request.model.value.eval point ^ 3
          rewrite [eval_scale]
          ring1
        · intro channel
          refine Fin.cases ?_ ?_ channel
          · change request.models.secondZero.value.eval point = _
            rewrite [request.models.secondZero_eval]
            change _ = (Polynomials.squaredBasePolynomial.scale (⟨3 / 4, 0⟩ : Canonical)).eval point *
              request.model.value.eval point ^ 5
            rewrite [eval_scale]
            ring1
          · intro channel
            refine Fin.cases ?_ (fun index => Fin.elim0 index) channel
            change request.models.secondOne.value.eval point = _
            rewrite [request.models.secondOne_eval]
            change _ = (Polynomials.weightedSquaredBasePolynomial.scale (⟨3 / 4, 0⟩ : Canonical)).eval point *
              request.model.value.eval point ^ 5
            rewrite [eval_scale]
            ring1

/-- Construct the original polynomial primitive from one actual retained six-form source coefficient.

The same original Request supplies its actual model, stage equation, shared
power cache and coefficient table. The primitive constructor consumes that
stored table literally, while the form's scaled numerator and pair count
remain the original typed indices.
-/
def primitive (request : Request cache current target) (channel : Fin 6) :
    InverseRootPrimitive.PrimitiveModel patch request.selection.stage
      ((Specification.Table.forms parameter channel).numerator.scale
        (Specification.Table.forms parameter channel).scale)
      (Specification.Table.forms parameter channel).denominatorPairs :=
  InverseRootPrimitive.PrimitiveModel.ofCoefficient patch request.selection.stage
    ((Specification.Table.forms parameter channel).numerator.scale (Specification.Table.forms parameter channel).scale)
    (Specification.Table.forms parameter channel).denominatorPairs (request.models.coefficient channel)
    (fun point => by
      have compiled := request.coefficient_eval channel point
      have same := congrArg (fun model : InverseRootPolynomial.Model
        (Paths.polynomial parameter) patch.base.box => model.value.eval point) request.model_eq
      exact compiled.trans (congrArg (fun value : Canonical =>
        match (Specification.Table.forms parameter channel).denominatorPairs with
        | 0 => ((Specification.Table.forms parameter channel).numerator.scale
            (Specification.Table.forms parameter channel).scale).eval point * value
        | remaining + 1 => ((Specification.Table.forms parameter channel).numerator.scale
            (Specification.Table.forms parameter channel).scale).eval point * value ^ (2 * (remaining + 1) + 1)) same))

/-- The primitive retains exactly the actual original coefficient cache selected from this same six-form Request. -/
theorem primitive_coefficient (request : Request cache current target) (channel : Fin 6) :
    (request.primitive channel).coefficient = request.models.coefficient channel := (rfl)

/-- A retained primitive coefficient readback transports its actual derivative to the canonical positive power. -/
private theorem primitive_derivative_readback {box : InverseRootPolynomial.Box}
    (model : InverseRootPolynomial.Model (Paths.polynomial parameter) box)
    (numerator primitive : InverseRootPolynomial.Polynomial) (index : Nat)
    (readback : ∀ point, primitive.eval point = numerator.eval point * model.value.eval point ^ (index + 1))
    (point : Canonical) :
    (Dense.Derivative.derivative primitive).eval point =
      (Dense.Derivative.derivative (numerator * Power.power model.value (index + 1))).eval point := by
  have same : (primitive - numerator * Power.power model.value (index + 1)).isZero = true := by
    apply Extensionality.isZero_of_eval_eq_zero
    intro sample
    rw [eval_sub, readback sample, eval_mul, Power.eval_power]
    exact sub_self _
  exact Dense.Derivative.eval_derivative_eq_of_sub_isZero same point

/-- The original finite connection identity uses the exact same cached cleared primitive coefficient. -/
private theorem connection_defect {box : InverseRootPolynomial.Box}
    (reduction : Connection.ConnectionReduction parameter)
    (model : InverseRootPolynomial.Model (Paths.polynomial parameter) box)
    (primitive : InverseRootPolynomial.Polynomial)
    (readback : ∀ point, primitive.eval point = reduction.primitiveNumerator.eval point * model.value.eval point)
    (coefficient : InverseRootPolynomial.Polynomial)
    (coefficientReadback : ∀ point, coefficient.eval point =
      2 * (Paths.polynomial parameter).eval point *
        (Dense.Derivative.derivative reduction.primitiveNumerator).eval point -
        reduction.primitiveNumerator.eval point * (Dense.Derivative.derivative (Paths.polynomial parameter)).eval point)
    (point : Canonical) :
    Clearance.connectionDenominator parameter *
        (InverseRootPolynomial.half *
          (reduction.parameterDerivativeNumerator.eval point * model.value.eval point ^ 3)) -
      reduction.basisNumerator.eval point * model.value.eval point -
        (Dense.Derivative.derivative primitive).eval point =
    -(reduction.basisNumerator.eval point * model.value.eval point * model.residual.eval point) -
      primitiveMismatch model reduction.primitiveNumerator coefficient 0 point := by
  rw [primitive_derivative_readback model reduction.primitiveNumerator primitive 0
    (fun sample => by rw [pow_one]; exact readback sample) point]
  have identity := Models.connection_model_identity reduction model point
  have canonicalDerivative := primitive_derivative_readback model reduction.primitiveNumerator
    (reduction.primitiveNumerator * model.value) 0
    (fun sample => by rw [eval_mul, pow_one]) point
  rw [canonicalDerivative] at identity
  have coefficientEqual :
      (Algebra.Quadratic.Pair.Polynomial.Expression.oddPrimitiveNumerator
        (Paths.polynomial parameter) reduction.primitiveNumerator 0).eval point = coefficient.eval point := by
    rw [coefficientReadback point]
    simp only [Algebra.Quadratic.Pair.Polynomial.Expression.oddPrimitiveNumerator,
      eval_sub, eval_scale, eval_mul, Nat.cast_zero, mul_zero, zero_add, one_mul]
    ring1
  rw [coefficientEqual] at identity
  change _ = -(reduction.basisNumerator.eval point * model.value.eval point * model.residual.eval point) -
    ((Dense.Derivative.derivative (reduction.primitiveNumerator * Power.power model.value 1)).eval point -
      InverseRootPolynomial.half * coefficient.eval point * model.value.eval point ^ 3)
  exact identity

/-- The cached original first connection coefficient and primitive have the internally derived common source bound. -/
theorem zero_error_le (request : Request cache current target) {point : Canonical}
    (inside : patch.box.Contains point) :
    Norm.Basic.normSq
      (request.rows.zero.eval point - (Dense.Derivative.derivative request.models.primitiveZero.value).eval point) ≤
        quarterRadius cache.scale request.selection.stage := by
  have pointInside := patch.box_refines.contains inside
  have bound := cache.zero.remainder.connection_bound cache.zero.delta request.selection.stage pointInside
  have primitiveReadback (sample : Canonical) : request.models.primitiveZero.value.eval sample =
      cache.zero.reduction.value.primitiveNumerator.eval sample * request.model.value.eval sample := by
    rw [request.models.primitiveZero_eval, cache.zero.reduction.eq]
    rfl
  have coefficientReadback (sample : Canonical) : cache.zero.delta.coefficient.eval sample =
      2 * (Paths.polynomial parameter).eval sample *
          (Dense.Derivative.derivative cache.zero.reduction.value.primitiveNumerator).eval sample -
        cache.zero.reduction.value.primitiveNumerator.eval sample *
          (Dense.Derivative.derivative (Paths.polynomial parameter)).eval sample := by
    rw [cache.zero.delta.coefficient_eq, cache.zero.delta.factor_eq, Nat.cast_zero, zero_add, one_mul]
  have identity := connection_defect cache.zero.reduction.value request.model request.models.primitiveZero.value
    primitiveReadback cache.zero.delta.coefficient coefficientReadback point
  have actual := request.rows.zero_form point
  rw [← cache.zero.reduction.eq] at actual
  rw [actual, identity]
  rw [request.model_eq, Norm.Basic.normSq_eq_canonical]
  exact bound.trans (quarterRadius_scale_mono cache.zeroScale_le request.selection.stage)

/-- The cached original second connection coefficient and primitive share the computed common source bound. -/
theorem one_error_le (request : Request cache current target) {point : Canonical}
    (inside : patch.box.Contains point) :
    Norm.Basic.normSq
      (request.rows.one.eval point - (Dense.Derivative.derivative request.models.primitiveOne.value).eval point) ≤
        quarterRadius cache.scale request.selection.stage := by
  have pointInside := patch.box_refines.contains inside
  have bound := cache.one.remainder.connection_bound cache.one.delta request.selection.stage pointInside
  have primitiveReadback (sample : Canonical) : request.models.primitiveOne.value.eval sample =
      cache.one.reduction.value.primitiveNumerator.eval sample * request.model.value.eval sample := by
    rw [request.models.primitiveOne_eval, cache.one.reduction.eq]
    rfl
  have coefficientReadback (sample : Canonical) : cache.one.delta.coefficient.eval sample =
      2 * (Paths.polynomial parameter).eval sample *
          (Dense.Derivative.derivative cache.one.reduction.value.primitiveNumerator).eval sample -
        cache.one.reduction.value.primitiveNumerator.eval sample *
          (Dense.Derivative.derivative (Paths.polynomial parameter)).eval sample := by
    rw [cache.one.delta.coefficient_eq, cache.one.delta.factor_eq, Nat.cast_zero, zero_add, one_mul]
  have identity := connection_defect cache.one.reduction.value request.model request.models.primitiveOne.value
    primitiveReadback cache.one.delta.coefficient coefficientReadback point
  have actual := request.rows.one_form point
  rw [← cache.one.reduction.eq] at actual
  rw [actual, identity, request.model_eq, Norm.Basic.normSq_eq_canonical]
  exact bound.trans (quarterRadius_scale_mono cache.oneScale_le request.selection.stage)

/-- A denominator-cleared scalar primitive identity identifies the same retained half coefficient. -/
private theorem half_coefficient {E N : Canonical} (cleared : 2 * E = N) :
    InverseRootPolynomial.half * N = E := by
  have halfTwice : InverseRootPolynomial.half * (2 : Canonical) = 1 := by decide
  calc
    _ = InverseRootPolynomial.half * (2 * E) := congrArg (InverseRootPolynomial.half * ·) cleared.symm
    _ = (InverseRootPolynomial.half * 2) * E := by ring1
    _ = E := by rw [halfTwice, one_mul]

/-- Retain the scalar discrepancy while replacing the canonical primitive by its actual cached coefficient table. -/
private theorem scalar_defect {box : InverseRootPolynomial.Box}
    (model : InverseRootPolynomial.Model (Paths.polynomial parameter) box)
    (primitive : InverseRootPolynomial.Polynomial)
    (readback : ∀ point, primitive.eval point =
      Polynomials.picardFuchsPrimitivePolynomial.eval point * model.value.eval point ^ 3)
    (coefficient : InverseRootPolynomial.Polynomial)
    (coefficientReadback : ∀ point, InverseRootPolynomial.half * coefficient.eval point =
      (Residual.picardFuchsResidualPolynomial parameter).eval point)
    (point : Canonical) :
    3 * parameter * (1 - parameter) * Polynomials.baseValue point ^ 2 * model.value.eval point ^ 5 +
        2 * (1 - 2 * parameter) * Polynomials.baseValue point * model.value.eval point ^ 3 - model.value.eval point -
        (Dense.Derivative.derivative primitive).eval point =
      model.residual.eval point *
          (2 * (1 - 2 * parameter) * Polynomials.baseValue point * model.value.eval point ^ 3 -
            model.value.eval point * (2 - model.residual.eval point)) -
        primitiveMismatch model Polynomials.picardFuchsPrimitivePolynomial coefficient 2 point := by
  rw [primitive_derivative_readback model Polynomials.picardFuchsPrimitivePolynomial primitive 2 readback point]
  rw [primitiveMismatch, coefficientReadback point]
  have identity := Models.scalar_model_identity model point
  have subtractDerivative (a b c d : Canonical) (same : a - b = d) :
      a - c = d - (c - b) := by
    rw [← same]
    ring1
  exact subtractDerivative _ _ _ _ identity

/-- The cached original scalar row and primitive share the internally derived common source bound. -/
theorem scalar_error_le (request : Request cache current target) {point : Canonical}
    (inside : patch.box.Contains point) :
    Norm.Basic.normSq
      (request.rows.scalar.eval point -
        (Dense.Derivative.derivative request.models.scalarPrimitive.value).eval point) ≤
        quarterRadius cache.scale request.selection.stage := by
  have pointInside := patch.box_refines.contains inside
  have bound := cache.scalar.remainder.scalar_bound cache.scalar.delta request.selection.stage pointInside
  have primitiveReadback := request.models.scalarPrimitive_eval
  have coefficientReadback (sample : Canonical) :
      InverseRootPolynomial.half * cache.scalar.delta.coefficient.eval sample =
        (Residual.picardFuchsResidualPolynomial parameter).eval sample := by
    have cleared := cache.scalar.reduction.clearedIdentity sample
    rw [Gaussian.GCD.derivative, Gaussian.GCD.derivative] at cleared
    have sameCoefficient := cache.scalar.delta.coefficient_eq sample
    rw [cache.scalar.delta.factor_eq] at sameCoefficient
    have three : ((2 : Nat) : Canonical) + 1 = 3 := by decide
    rw [three] at sameCoefficient
    have same : 2 * cache.scalar.reduction.residualNumerator.eval sample =
        cache.scalar.delta.coefficient.eval sample := by
      rw [sameCoefficient]
      calc
        _ = 2 * (Dense.Derivative.derivative cache.scalar.reduction.primitiveNumerator).eval sample *
            (Paths.polynomial parameter).eval sample - 3 * cache.scalar.reduction.primitiveNumerator.eval sample *
              (Dense.Derivative.derivative (Paths.polynomial parameter)).eval sample := cleared
        _ = _ := by ring1
    have result := half_coefficient same
    have residualEqual : cache.scalar.reduction.residualNumerator =
        Residual.picardFuchsResidualPolynomial parameter :=
      congrArg Residual.PicardFuchsReduction.residualNumerator cache.scalar.reduction_eq
    exact result.trans (congrArg (fun polynomial => polynomial.eval sample) residualEqual)
  have identity := scalar_defect request.model request.models.scalarPrimitive.value
    primitiveReadback cache.scalar.delta.coefficient coefficientReadback point
  have samePrimitive :
      cache.scalar.reduction.primitiveNumerator = Polynomials.picardFuchsPrimitivePolynomial := by
    rw [cache.scalar.reduction_eq]
    rfl
  have sameMismatch : primitiveMismatch (patch.base.model.refine request.selection.stage)
      cache.scalar.reduction.primitiveNumerator cache.scalar.delta.coefficient 2 point =
    primitiveMismatch (patch.base.model.refine request.selection.stage)
      Polynomials.picardFuchsPrimitivePolynomial cache.scalar.delta.coefficient 2 point :=
    congrArg (fun numerator => primitiveMismatch (patch.base.model.refine request.selection.stage)
      numerator cache.scalar.delta.coefficient 2 point) samePrimitive
  rw [sameMismatch] at bound
  have sameCoefficient : cache.scalar.coefficient.eval point =
      2 * (1 - 2 * parameter) * Polynomials.baseValue point := by
    rw [cache.scalar.coefficient_eq, eval_scale, Polynomials.basePolynomial_eval]
    rfl
  rw [sameCoefficient] at bound
  rw [request.rows.scalar_form, identity, request.model_eq, Norm.Basic.normSq_eq_canonical]
  exact bound.trans (quarterRadius_scale_mono cache.scalarScale_le request.selection.stage)

end Request

end Purelib.Curves.Legendre.Periods.Jets.Source
