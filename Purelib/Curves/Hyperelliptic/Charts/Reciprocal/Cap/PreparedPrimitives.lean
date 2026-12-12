module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Approximation.Rational.Budget.Spatial
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocalCurve
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Polynomial.Dense.Derivative
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
import Purelib.Curves.Hyperelliptic.Integration.UniformPreparedPrimitives
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Algebra.Field.ExplicitField
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Apart
import Purelib.Approximation.Request.PairedFloors
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.CoordinateSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.EndpointComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Owners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.SegmentComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRootRequests
import Purelib.Integration.InverseModel.InverseModelPrimitiveBounds
import Purelib.Integration.InverseModel.InverseModelRootChannels
import Purelib.Integration.InverseModel.InverseModelRootRequests
import Purelib.Integration.InverseModel.InverseModelRootSamples
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.TracedPrimitiveNeighborhood
import Purelib.Curves.Hyperelliptic.Readings.PreparedObservationNeighborhoods
import Purelib.Curves.Hyperelliptic.Readings.SeededPrimitiveBounds
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Purelib.Tactic.Ring

open Purelib.Integration.Readings

open Purelib.Approximation

open Purelib.Data.Gaussian.Norm

public section

/-!
# Cap increments compared with actual prepared integration blocks

Negate the retained local primitive and its coefficient, preserving its
Taylor bound and inverse-model stage. The resulting positive differential
model feeds the existing prepared integrator on the original uniform patch.
The request pays both comparisons, including the reciprocal minus sign.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedPrimitives

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Budget
open Purelib.Approximation.Rational.Budget.Spatial
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Integration.Polynomial.Gaussian.Path.Basic
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic
open _root_.Purelib.Polynomial.Dense.Basic renaming CoefficientPolynomial -> Dense
open Purelib.Polynomial.Dense.Gaussian.Primitive
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Readings

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive (PrimitiveModel)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover (Parent ParentData)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator differentialNumerator_eval)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Approximation.Rational.Budget.Spatial (SpatialBudget)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (DirectParentBlock
  directParentBlockAtDepth)

/-- Negate the retained coefficient and primitive while preserving the original rectangle and Taylor remainder ceiling.
-/
@[expose] public def negativePrimitive {coefficient : InverseRootPolynomial.Polynomial} {box :
  Rational.Box}
    (primitive : Certificate.DensePrimitive coefficient box) :
    Certificate.DensePrimitive (-coefficient) box where
  value := -primitive.value
  derivative_eq := fun point => by
    change (Derivative.derivative (-primitive.value)).eval point = _
    rw [Derivative.eval_derivative_neg, eval_neg]
    exact congrArg Neg.neg (primitive.derivative_eq point)
  remainderBound := primitive.remainderBound
  remainderBound_nonnegative := primitive.remainderBound_nonnegative
  increment_bound := by
    intro first last firstInside lastInside
    simp only [eval_neg]
    rw [show -primitive.value.eval last - -primitive.value.eval first -
      -coefficient.eval first * (last - first) =
        -(primitive.value.eval last - primitive.value.eval first - coefficient.eval first * (last - first)) by ring1,
      Basic.normSq_neg]
    exact primitive.increment_bound firstInside lastInside

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differential genus} {count : Nat}
  {parent : Parent curve differential} {data : ParentData cap differential count parent}

/-- This model shares the retained primitive's coefficients and remainder budget through finite negation. No inverse
refinement or integration is repeated. -/
@[expose] public def positiveModel {index : Nat} {box : Rational.Box}
    {capSample : Primitives.Sample cap differential index box}
    (sample : PrimitiveComparison.Sample data.data capSample) :
    PrimitiveModel data.terminal.neighborhood.patch index
      (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential)) where
  coefficient := -sample.retained.primitive.coefficient
  coefficient_eq := fun point => by
    rw [eval_neg, sample.retained.primitive.coefficient_eq, data.comparison.numerator_eq,
      differentialNumerator_eval]
    ring1
  primitive := negativePrimitive
    sample.retained.primitive.primitive

/-- Cached budget, cap request, numerator bound, scales, stages, spatial budget and block for `Request`. -/
structure RequestData (data : ParentData cap differential count parent) (floor : Nat) where
  /-- The retained quarter target shared by cap and integration comparisons. -/
  budget : InverseRootPolynomial.Coordinate
  /-- The retained original cap endpoint and segment comparison request. -/
  capRequest : PrimitiveComparison.Request data.data budget floor
  /-- The cached finite squared-norm ceiling for the original reversed differential numerator. -/
  numeratorBound : InverseRootPolynomial.Coordinate
  /-- The cached original prepared-integral root error scale. -/
  scale : InverseRootPolynomial.Coordinate
  /-- The selected polynomial stage paying the original integration allocation. -/
  modelIndex : Nat
  /-- The shared original polynomial stage paying both cap and integration requests. -/
  index : Nat
  /-- The retained finite spatial budget on the original parent movement and model bounds. -/
  spatial : SpatialBudget (budget / 8) (PreparedPrimitiveRequests.movement parent)
    (4 * (4 * data.comparison.primitiveBounds.bound) * PreparedPrimitiveRequests.movement parent)
    (PreparedPrimitiveRequests.errorWeight (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
      data.terminal.neighborhood.patch numeratorBound (PreparedPrimitiveRequests.movement parent))
    (PreparedPrimitiveRequests.preparedScale parent)
    (PreparedPrimitiveRequests.denominatorLower (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
      data.terminal.neighborhood.patch)
    (PreparedPrimitiveRequests.preparationDepth parent)
  /-- The actual original direct parent refinement block selected by the retained spatial budget. -/
  block : DirectParentBlock parent

/-- Target-positivity, quarter-budget and numerator-ceiling laws for `Request`. -/
structure RequestBudgetLaws (data : ParentData cap differential count parent)
    (target : InverseRootPolynomial.Coordinate) (floor : Nat)
    (payload : RequestData data floor) : Prop where
  /-- The original requested increment accuracy target is strictly positive. -/
  positive : 0 < target
  /-- The retained budget is exactly one quarter of the original target. -/
  budget_eq : payload.budget = target / 4
  /-- The cached numerator ceiling is nonnegative. -/
  numerator_nonnegative : 0 ≤ payload.numeratorBound
  /-- The original differential numerator satisfies the cached ceiling throughout the retained neighborhood. -/
  numerator_le :
    ∀ point, data.terminal.neighborhood.patch.box.Contains point →
      Basic.normSq ((differentialNumerator
        (HyperellipticReciprocal.reversedDifferential differential)).eval point) ≤ payload.numeratorBound

/-- Root-scale, stage-selection and direct-block alignment laws for `Request`. -/
structure RequestStageLaws (data : ParentData cap differential count parent) (floor : Nat)
    (payload : RequestData data floor) : Prop where
  /-- The scale uses the original neighborhood, numerator ceiling and retained parent movement. -/
  scale_eq :
    payload.scale =
      PreparedPrimitiveRequests.rootScale (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
        data.terminal.neighborhood.patch payload.numeratorBound (PreparedPrimitiveRequests.movement parent)
  /-- The model stage is the original finite geometric search with the requested floor. -/
  modelIndex_eq : payload.modelIndex = firstQuarterBelow payload.scale floor ((payload.budget / 8) / 3)
  /-- The shared stage is the maximum of the original cap and integration floors. -/
  index_eq : payload.index = max payload.capRequest.index payload.modelIndex
  /-- The retained child block has exactly the selected spatial depth. -/
  block_depth : payload.block.depth = payload.spatial.depth
  /-- The retained child block has exactly the selected root-diameter bound. -/
  block_rootDiameter : payload.block.rootDiameter = payload.spatial.rootDiameter

/-- A shared cap and prepared-integral accuracy request on the original retained parent patch.

It keeps the numerator ceiling, polynomial floor and actual spatial child block, with exact equations tying each cache
to the original request. -/
structure Request (data : ParentData cap differential count parent)
    (target : InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The cached budget, cap request, numerator bound, scales, stages, spatial budget and block. -/
  payload : RequestData data floor
  /-- The target-positivity, quarter-budget and numerator-ceiling laws. -/
  budgetLaws : RequestBudgetLaws data target floor payload
  /-- The root-scale, stage-selection and direct-block alignment laws. -/
  stageLaws : RequestStageLaws data floor payload

constructive_injectivity Request

namespace Request

/-- Select a shared cap and integration floor and retain the original paid spatial refinement block. -/
@[expose] public def build (data : ParentData cap differential count parent) (target : InverseRootPolynomial.Coordinate)
  (positive : 0 < target) (floor : Nat)
    (proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter) :
    Request data target floor :=
  let budget := target / 4
  have budgetPositive : 0 < budget := Fraction.Order.Field.div_pos_direct positive (by decide)
  let capRequest := PrimitiveComparison.Request.build data.data budget budgetPositive floor
  let numeratorBound := Gaussian.Bounds.Box.denseEvalNormBound
    (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential))
      data.terminal.neighborhood.patch.box
  let scale := PreparedPrimitiveRequests.rootScale (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
    data.terminal.neighborhood.patch numeratorBound
    (PreparedPrimitiveRequests.movement parent)
  let modelIndex := firstQuarterBelow scale floor ((budget / 8) / 3)
  have numeratorNonnegative := (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg
    (differentialNumerator (HyperellipticReciprocal.reversedDifferential differential))
      data.terminal.neighborhood.patch.box).1
  let spatial := SpatialBudget.acquire (budget / 8) (PreparedPrimitiveRequests.movement parent)
    (4 * (4 * data.comparison.primitiveBounds.bound) * PreparedPrimitiveRequests.movement parent)
    (PreparedPrimitiveRequests.errorWeight (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
      data.terminal.neighborhood.patch numeratorBound (PreparedPrimitiveRequests.movement parent))
    (PreparedPrimitiveRequests.preparedScale parent) (PreparedPrimitiveRequests.denominatorLower (curve :=
      HyperellipticReciprocalCurve.reciprocalCurve curve) data.terminal.neighborhood.patch)
    (PreparedPrimitiveRequests.preparationDepth parent)
    (Fraction.Order.Field.div_pos_direct budgetPositive (by decide)) (PreparedPrimitiveRequests.movement_nonnegative
      parent)
    (Fraction.Order.Arithmetic.mul_nonneg_direct
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
        (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) data.comparison.primitiveBounds.bound_nonnegative))
      (PreparedPrimitiveRequests.movement_nonnegative parent))
    (PreparedPrimitiveRequests.errorWeight_nonnegative (curve := HyperellipticReciprocalCurve.reciprocalCurve curve) _
      numeratorNonnegative (PreparedPrimitiveRequests.movement_nonnegative parent))
    (PreparedPrimitiveRequests.preparedScale_nonnegative parent) (PreparedPrimitiveRequests.denominatorLower_positive
      (curve := HyperellipticReciprocalCurve.reciprocalCurve curve) _)
  let block := directParentBlockAtDepth parent proper spatial.rootDiameter
    spatial.rootDiameter_positive spatial.depth spatial.prepared_depth
  ⟨⟨budget, capRequest, numeratorBound, scale, modelIndex, max capRequest.index modelIndex, spatial, block⟩,
    ⟨positive, rfl, (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg _ _).1,
      (fun _ inside => Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound _ inside)⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

variable {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The retained quarter target shared by cap and integration comparisons. -/
abbrev budget (request : Request data target floor) : InverseRootPolynomial.Coordinate :=
  request.payload.budget

/-- The retained original cap endpoint and segment comparison request. -/
abbrev capRequest (request : Request data target floor) :
    PrimitiveComparison.Request data.data request.budget floor :=
  request.payload.capRequest

/-- The cached finite squared-norm ceiling for the original reversed differential numerator. -/
abbrev numeratorBound (request : Request data target floor) : InverseRootPolynomial.Coordinate :=
  request.payload.numeratorBound

/-- The cached original prepared-integral root error scale. -/
abbrev scale (request : Request data target floor) : InverseRootPolynomial.Coordinate :=
  request.payload.scale

/-- The selected polynomial stage paying the original integration allocation. -/
abbrev modelIndex (request : Request data target floor) : Nat :=
  request.payload.modelIndex

/-- The shared original polynomial stage paying both cap and integration requests. -/
abbrev index (request : Request data target floor) : Nat :=
  request.payload.index

/-- The retained finite spatial budget on the original parent movement and model bounds. -/
abbrev spatial (request : Request data target floor) :
    SpatialBudget (request.budget / 8) (PreparedPrimitiveRequests.movement parent)
      (4 * (4 * data.comparison.primitiveBounds.bound) * PreparedPrimitiveRequests.movement parent)
      (PreparedPrimitiveRequests.errorWeight (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
        data.terminal.neighborhood.patch request.numeratorBound (PreparedPrimitiveRequests.movement parent))
      (PreparedPrimitiveRequests.preparedScale parent)
      (PreparedPrimitiveRequests.denominatorLower (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
        data.terminal.neighborhood.patch)
      (PreparedPrimitiveRequests.preparationDepth parent) :=
  request.payload.spatial

/-- The actual original direct parent refinement block selected by the retained spatial budget. -/
abbrev block (request : Request data target floor) : DirectParentBlock parent :=
  request.payload.block

/-- The original requested increment accuracy target is strictly positive. -/
theorem positive (request : Request data target floor) : 0 < target :=
  request.budgetLaws.positive

/-- The retained budget is exactly one quarter of the original target. -/
theorem budget_eq (request : Request data target floor) : request.budget = target / 4 :=
  request.budgetLaws.budget_eq

/-- The cached numerator ceiling is nonnegative. -/
theorem numerator_nonnegative (request : Request data target floor) : 0 ≤ request.numeratorBound :=
  request.budgetLaws.numerator_nonnegative

/-- The original differential numerator satisfies the cached ceiling throughout the retained neighborhood. -/
theorem numerator_le (request : Request data target floor) :
    ∀ point, data.terminal.neighborhood.patch.box.Contains point →
      Basic.normSq ((differentialNumerator
        (HyperellipticReciprocal.reversedDifferential differential)).eval point) ≤ request.numeratorBound :=
  request.budgetLaws.numerator_le

/-- The scale uses the original neighborhood, numerator ceiling and retained parent movement. -/
theorem scale_eq (request : Request data target floor) :
    request.scale =
      PreparedPrimitiveRequests.rootScale (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
        data.terminal.neighborhood.patch request.numeratorBound (PreparedPrimitiveRequests.movement parent) :=
  request.stageLaws.scale_eq

/-- The model stage is the original finite geometric search with the requested floor. -/
theorem modelIndex_eq (request : Request data target floor) :
    request.modelIndex = firstQuarterBelow request.scale floor ((request.budget / 8) / 3) :=
  request.stageLaws.modelIndex_eq

/-- The shared stage is the maximum of the original cap and integration floors. -/
theorem index_eq (request : Request data target floor) :
    request.index = max request.capRequest.index request.modelIndex :=
  request.stageLaws.index_eq

/-- The retained child block has exactly the selected spatial depth. -/
theorem block_depth (request : Request data target floor) :
    request.block.depth = request.spatial.depth :=
  request.stageLaws.block_depth

/-- The retained child block has exactly the selected root-diameter bound. -/
theorem block_rootDiameter (request : Request data target floor) :
    request.block.rootDiameter = request.spatial.rootDiameter :=
  request.stageLaws.block_rootDiameter

/-- The retained quarter-target comparison budget is strictly positive. -/
theorem budget_positive (request : Request data target
  floor) : 0 < request.budget := by
  rw [request.budget_eq]
  exact Fraction.Order.Field.div_pos_direct request.positive (by decide)

/-- The shared cap and integration polynomial stage respects the original requested floor. -/
theorem floor_le (request : Request data target floor) :
  floor ≤ request.index := by
  rw [request.index_eq]
  exact request.capRequest.floor_le.trans (Data.Nat.Order.le_max_left _ _)

/-- Every later shared polynomial stage pays the retained prepared-integral root error allocation. -/
theorem polynomial_accurate (request : Request data target
  floor) {index : Nat} (later : request.index ≤ index) :
    quarterRadius (PreparedPrimitiveRequests.rootScale (curve :=
      HyperellipticReciprocalCurve.reciprocalCurve curve) data.terminal.neighborhood.patch request.numeratorBound
      (PreparedPrimitiveRequests.movement parent)) index < (request.budget / 8) / 3 := by
  have nonnegative : 0 ≤ request.scale := by
    rw [request.scale_eq]
    exact PreparedPrimitiveRequests.rootScale_nonnegative (curve := HyperellipticReciprocalCurve.reciprocalCurve curve)
      _ request.numerator_nonnegative
      (PreparedPrimitiveRequests.movement_nonnegative parent)
  have selected : request.modelIndex ≤ index := (Data.Nat.Order.le_max_right _ _).trans (request.index_eq ▸
    later)
  rw [← request.scale_eq]
  apply (quarterRadius_antitone nonnegative selected).trans_lt
  rw [request.modelIndex_eq]
  exact firstQuarterBelow_accurate request.scale nonnegative floor _
    (Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Field.div_pos_direct request.budget_positive (by decide)) (by decide))

end Request

/-- The original prepared integration block approximates its retained primitive increment under the exact
patch-neighborhood identity. -/
private theorem integral_error {target : InverseRootPolynomial.Coordinate} (patch :
  UniformPrimitiveSheetCompatibility.PreparedPatch parent)
    (neighborhood : ContinuedNeighborhood (HyperellipticReciprocal.polynomial curve) count)
    (equal : neighborhood = patch.neighborhood count)
    (request : PreparedPrimitiveRequests.Request parent neighborhood target) (positive : 0 < target)
    (finishInside : neighborhood.box.Contains (parent.edge.point 1)) :
    Basic.normSq (request.model.primitive.value.eval (parent.edge.point 1) -
      request.model.primitive.value.eval (parent.edge.point 0) -
      (PathModel.mk (request.block.children.map CenteredEdge.model)).integralSample) < 8 * target := by
  cases equal
  have scalar := UniformPreparedPrimitives.request_integral_error_lt
    patch request positive finishInside
  rw [← Basic.normSq_eq_canonical] at scalar
  exact scalar

/-- Retain the actual block and its integral alongside the cap endpoint reading. The exact sign equation includes
primitive constants at every point. -/
structure Sample {target : InverseRootPolynomial.Coordinate} {floor : Nat} (request :
  Request data target floor)
    {index : Nat} {box : Rational.Box} (capSample : Primitives.Sample cap differential index box) where
  /-- The cached original cap primitive comparison sample. -/ retained : PrimitiveComparison.Sample data.data capSample
  /-- The prepared-integral request consuming the same retained primitive through its exact finite negation. -/
    integration : PreparedPrimitiveRequests.Request parent data.terminal.neighborhood.patch (request.budget / 8)
  /-- The integration request reuses exactly the original retained child block. -/ block_eq : integration.block =
    request.block
  /-- The retained integration request uses exactly the supplied original cap sample stage. -/ index_eq :
    integration.index = index
  /-- At every point the retained integration primitive is the negative of the original cap comparison primitive. -/
    sign : ∀ point, integration.model.primitive.value.eval point = -retained.retained.primitive.primitive.value.eval
    point
  /-- The cached original cap endpoint increment. -/ increment : InverseRootPolynomial.Gaussian
  /-- The cached increment is exactly the original cap request applied to its retained sample. -/ increment_eq :
    increment = request.capRequest.increment retained
  /-- The cached original prepared child-block integral sample. -/ integral : InverseRootPolynomial.Gaussian
  /-- The cached integral is exactly the original retained child-block model sum. -/ integral_eq : integral =
    (PathModel.mk (integration.block.children.map CenteredEdge.model)).integralSample

constructive_injectivity Sample

namespace Sample

variable {target : InverseRootPolynomial.Coordinate} {floor : Nat} {request :
  Request data target floor}
  {index : Nat} {box : Rational.Box} {capSample :
    Primitives.Sample cap differential index box}

/-- Reuse the supplied cap sample, negate its retained primitive into the original integration request, and cache both
exact readings. -/
@[expose] public def build (request : Request data target
  floor) (capSample : Primitives.Sample cap differential index box)
    (later : request.index ≤ index) :
    Sample request capSample :=
  let retained := PrimitiveComparison.Sample.build data.data capSample
  let integration : PreparedPrimitiveRequests.Request parent data.terminal.neighborhood.patch (request.budget / 8) :=
    { numeratorBound := request.numeratorBound
      numerator_nonnegative := request.numerator_nonnegative
      numerator_le := fun point inside => by
        have scalar := request.numerator_le point inside
        rw [Basic.normSq_eq_canonical] at scalar
        exact scalar
      index := index
      model := positiveModel retained
      polynomial_accurate := request.polynomial_accurate later
      budget := request.spatial
      block := request.block
      block_depth := request.block_depth
      block_rootDiameter := request.block_rootDiameter }
  ⟨retained, integration, rfl, rfl, (fun point => eval_neg _ point), request.capRequest.increment
    retained, rfl,
    (PathModel.mk (integration.block.children.map CenteredEdge.model)).integralSample, rfl⟩

/-- The positive prepared integral cancels the cap increment to the supplied accuracy, with the complete operational
child-block discrepancy included. -/
theorem accurate_at (sample : Sample request capSample)
  (later : request.index ≤ index)
    (firstIndex lastIndex : Nat)
    (firstLater : request.capRequest.first.coordinate.rightIndex ≤ firstIndex)
    (lastLater : request.capRequest.last.coordinate.rightIndex ≤ lastIndex) :
    Basic.normSq (sample.retained.increment firstIndex lastIndex + sample.integral) < target
      := by
  let primitiveIncrement := sample.retained.retained.primitive.primitive.value.eval data.segment.comparison.last -
    sample.retained.retained.primitive.primitive.value.eval data.segment.comparison.first
  have capError : Basic.normSq ((sample.retained.increment firstIndex lastIndex) -
    primitiveIncrement) < request.budget := by
    exact request.capRequest.accurate sample.retained ((Data.Nat.Order.le_max_left _ _).trans (request.index_eq
      ▸ later)) firstLater lastLater
  have integrationError := integral_error data.patch
    data.terminal.neighborhood.patch data.patch_eq sample.integration
    (Fraction.Order.Field.div_pos_direct request.budget_positive (by decide)) (data.last_eq ▸ data.segment.lastInside)
  rw [sample.sign, sample.sign, ← sample.integral_eq, ← data.first_eq, ← data.last_eq] at integrationError
  have integrationPaid : Basic.normSq (primitiveIncrement + sample.integral) <
    request.budget := by
    rw [show -sample.retained.retained.primitive.primitive.value.eval data.segment.comparison.last -
      -sample.retained.retained.primitive.primitive.value.eval data.segment.comparison.first - sample.integral =
        -(primitiveIncrement + sample.integral) by dsimp only [primitiveIncrement]; ring1,
      Basic.normSq_neg] at integrationError
    exact integrationError.trans_eq (by
      rw [Fraction.Field.mul_comm]
      exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  rw [show (sample.retained.increment firstIndex lastIndex) + sample.integral =
    ((sample.retained.increment firstIndex lastIndex) - primitiveIncrement) + (primitiveIncrement + sample.integral) by
      ring1]
  apply (Bounds.normSq_add_le_two _ _).trans_lt
  apply (Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by
      decide : (0 : InverseRootPolynomial.Coordinate) < 2)
    (Fraction.Order.Arithmetic.add_lt_add_direct capError integrationPaid)).trans_eq
  rw [show 2 * (request.budget + request.budget) = request.budget * 4 by ring1, request.budget_eq]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)

/-- The cached original readings remain a specialization of the same comparison, while chart consumers may advance
either endpoint independently. -/
theorem accurate (sample : Sample request capSample)
  (later : request.index ≤ index) :
    Basic.normSq (sample.increment + sample.integral) < target := by
  rw [sample.increment_eq]
  exact sample.accurate_at later _ _ (Nat.le_refl _) (Nat.le_refl _)

end Sample
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedPrimitives
