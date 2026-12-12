module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Membership
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandBank
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Rectangular.PathArea
import Purelib.Roots.State.Raw

import Purelib.Geometry.Path.Gaussian.BoundaryRibbon
import Purelib.Geometry.Path.Gaussian.IncrementArea
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveComparison
public import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSideArea
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Roots.Newton.Band.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Vanishing area of the retained Newton-boundary polynomial bank

The area comparison uses the actual resampled children, whose prepared
integral area is already controlled. The resampling certificate retains the
whole original polynomial bank, not just an equal endpoint sum.
-/

namespace Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveArea

open Purelib.Data.Rat in
/-- The rational coordinate carrier of the retained area bounds. -/
private abbrev Coordinate := Fraction.Rational
open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier of the original area summaries. -/
private abbrev Gaussian := Basic.Canonical

open Purelib.Roots.Newton.Band
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandBank (RefinedBoundaryParents)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveComparison (PrimitiveSample)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (PrimitiveSumRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples.Sample
  (preparedDensity preparedDensity_nonnegative preparedDensity_movement_le prepared_integral_bound)
open Purelib.Integration.Readings.PreparedPrimitiveRequests (movement)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Integration.Path.IncrementArea (Summary pathArea)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {ambient : Geometry.Rational.Box} {current : Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target accuracy : Data.Rat.Fraction.Rational} {band : PreparedBandRequest fixed target}

open Purelib.Data.Gaussian in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original refined boundary child satisfies its retained prepared-density bound.

The child's actual starting point and certified model error determine the same original integral sample and movement
factor. -/
theorem RefinedBoundaryParents.child_density_bound {parents : List (CenteredEdge curve differential)}
    (bank : RefinedBoundaryParents band parents) :
    ∀ child ∈ bank.blocks.children,
      normSq child.model.integralSample ≤ preparedDensity
        band.sample fixed band.error * child.edge.pointMovement := by
  induction bank with
  | nil => intro _ member; exact False.elim (List.not_mem_nil member)
  | cons head tail ih =>
      intro child member
      rcases Purelib.Data.List.Membership.mem_append.mp member with member | member
      · rw [Norm.Basic.normSq_eq_canonical]
        exact prepared_integral_bound band.sample fixed child
          (head.boundary.child_starts head.refinement.block child member)
          (head.refinement.child_error member) band.error_accurate
      · exact ih child member

namespace PrimitiveSample

variable {parents : List (CenteredEdge curve differential)} {primitive : PrimitiveSumRequest parents count accuracy}

open Purelib.Integration.Path in
open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Cached original primitive and prepared-increment area summaries with exact total readbacks.

Both summaries are indexed by the actual ordered increment lists, retaining the original primitive request sum and
prepared integral sample. -/
structure AreaSample (result : PrimitiveSample band primitive) where
  /-- The cached summary of the original flattened primitive source increments. -/ source : Summary
    ((PreparedPrimitiveSideArea.areaBlocks result.sample.requests).map Prod.fst).flatten
  /-- The cached summary of the original prepared child-model increments. -/ prepared : Summary
    (PathArea.increments (PathModel.mk (result.sample.blocks.children.map CenteredEdge.model)))
  /-- The source summary total is exactly the retained original primitive sum. -/ source_total : source.total =
    primitive.primitiveSum
  /-- The prepared summary total is exactly the original integral sample. -/ prepared_total : prepared.total =
    result.sample.integralSample

constructive_injectivity AreaSample

open Purelib.Integration.Path in
open Purelib.Integration.Polynomial.Gaussian.Path in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Cache the original source and prepared increment summaries with their exact totals.

The source uses the retained primitive area blocks, while the prepared summary uses the original child models in their
stored order. -/
@[expose] def areaSample (result : PrimitiveSample band primitive) : AreaSample result := by
  let source := Summary.build ((PreparedPrimitiveSideArea.areaBlocks result.sample.requests).map
    Prod.fst).flatten
  let prepared := PathArea.sample (PathModel.mk (result.sample.blocks.children.map CenteredEdge.model))
  refine ⟨source, prepared, ?_, ?_⟩
  · rw [source.total_eq, PreparedPrimitiveSideArea.areaBlocks_left_total result.sample.requests, ←
      result.sample.increments_eq,
      ← result.sample.primitiveSum_eq, result.sum_eq]
  · exact (PathArea.sample_total _).trans result.sample.integralSample_eq.symm

section
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Integration.Polynomial.Gaussian.Path
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Readings
open Purelib.Curves.Hyperelliptic.RootContinuation
/-- Bound the area difference of the original primitive and prepared paths at a retained dyadic depth.

The exact parent count and quarter-radius movement bounds give 128 times accuracy times prepared density times distance
plus accuracy. -/
theorem area_comparison_bound (result : PrimitiveSample band primitive) (distance : Fraction.Rational) (depth : Nat)
    (distanceNonnegative : 0 ≤ distance) (countEq : parents.length = 2 ^ depth)
    (movements : ∀ parent ∈ parents, movement parent ≤ quarterRadius distance
      depth) :
    normSq (pathArea ((PreparedPrimitiveSideArea.areaBlocks
      result.sample.requests).map Prod.fst).flatten -
      pathArea (PathArea.increments (PathModel.mk (result.sample.blocks.children.map
        CenteredEdge.model)))) ≤
        128 * accuracy * (preparedDensity band.sample fixed band.error * distance +
          accuracy) := by
  rw [result.sample.blocks_eq]
  have targetLe : result.sample.localTarget ≤ accuracy := by
    rw [result.sample.localTarget_eq]
    exact Budget.Aggregate.perTerm_le result.sample.target_positive.le _
  have countPaid : (parents.length : Fraction.Rational) ^ 2 * result.sample.localTarget ≤ accuracy := by
    rw [result.sample.localTarget_eq]
    simpa only [pow_two, Fraction.Field.mul_assoc, -eq_self, -iff_self] using
      (Budget.Aggregate.count_mul_perTerm_lt result.sample.target_positive parents.length).le
  rw [Norm.Basic.normSq_eq_canonical]
  apply PreparedPrimitiveSideArea.dyadic_area_error result.sample.requests result.sample.localTarget_positive
    result.sample.target_positive
    (preparedDensity_nonnegative band.sample fixed band.errorPositive.le)
      distanceNonnegative depth countEq targetLe countPaid movements
  intro child member
  rw [← Norm.Basic.normSq_eq_canonical]
  apply RefinedBoundaryParents.child_density_bound result.boundary child
  rw [result.blocks_eq, result.sample.blocks_eq]
  exact member

/-- Bound the original primitive path area using its paid density and retained movement radius.

The same dyadic parent count and movement bounds yield 256 times accuracy times accuracy plus target, plus 32 times
target squared. -/
theorem primitive_area_bound (result : PrimitiveSample band primitive) (distance : Fraction.Rational) (depth : Nat)
    (distanceNonnegative : 0 ≤ distance) (countEq : parents.length = 2 ^ depth)
    (movementLe : distance ≤ 32 * band.sample.output.radius ^ 2)
    (movements : ∀ parent ∈ parents, movement parent ≤ quarterRadius distance
      depth) :
    normSq (pathArea ((PreparedPrimitiveSideArea.areaBlocks
      result.sample.requests).map Prod.fst).flatten) ≤
      256 * accuracy * (accuracy + target) + 32 * target ^ 2 := by
  have densityNonnegative := preparedDensity_nonnegative band.sample fixed
    band.errorPositive.le
  have densityPaid := (Arithmetic.mul_le_mul_of_nonneg_left_direct movementLe densityNonnegative).trans
    ((preparedDensity_movement_le band.sample fixed band.error_le_one
      band.radius_le_one).trans band.paid)
  have comparison := (area_comparison_bound result distance depth
    distanceNonnegative countEq movements).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add densityPaid le_rfl)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) result.sample.target_positive.le))
  have prepared := (result.area_density_bound distance depth distanceNonnegative countEq movements).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct densityNonnegative distanceNonnegative) densityPaid 2) (by decide))
  have estimate := Norm.Bounds.normSq_add_le_two
    (pathArea ((PreparedPrimitiveSideArea.areaBlocks result.sample.requests).map Prod.fst).flatten -
      pathArea (PathArea.increments (PathModel.mk (result.sample.blocks.children.map
        CenteredEdge.model))))
    (pathArea (PathArea.increments (PathModel.mk (result.sample.blocks.children.map
      CenteredEdge.model))))
  rw [sub_add_cancel] at estimate
  exact estimate.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (add_le_add comparison prepared) (by decide)).trans_eq (by ring1))

end

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The cached original source area satisfies the retained primitive-area payment. -/
theorem AreaSample.paid {result : PrimitiveSample band primitive} (sample : AreaSample result) (distance :
  Fraction.Rational) (depth : Nat)
    (distanceNonnegative : 0 ≤ distance) (countEq : parents.length = 2 ^ depth)
    (movementLe : distance ≤ 32 * band.sample.output.radius ^ 2)
    (movements : ∀ parent ∈ parents, movement parent ≤ quarterRadius distance
      depth) :
    normSq sample.source.area ≤ 256 * accuracy * (accuracy + target) + 32 * target ^ 2 := by
  rw [sample.source.area_eq]
  exact primitive_area_bound result distance depth distanceNonnegative
    countEq movementLe movements

open Purelib.Data.Gaussian in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Readings in
/-- The original anchored trace area splits into its cached source area and endpoint ribbon. -/
theorem AreaSample.trace_eq {result : PrimitiveSample band primitive} (sample : AreaSample result) (anchor :
  Basic.Canonical) :
    IncrementArea.traceArea anchor ((PreparedPrimitiveSideArea.areaBlocks result.sample.requests).map Prod.fst).flatten
      =
      sample.source.area + BoundaryRibbon.area anchor sample.source.total := by
  rw [IncrementArea.traceArea_eq, ← sample.source.area_eq, ← sample.source.total_eq]

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Bound the original anchored trace area with separate area and endpoint payments.

The retained dyadic count and movement bounds give the original 512/64 area factors and the anchor-norm endpoint term
with factor 16. -/
theorem AreaSample.trace_bound {result : PrimitiveSample band primitive} (sample : AreaSample result) (anchor :
  Basic.Canonical)
    (distance : Fraction.Rational) (depth : Nat) (distanceNonnegative : 0 ≤ distance) (countEq : parents.length = 2 ^
      depth)
    (movementLe : distance ≤ 32 * band.sample.output.radius ^ 2)
    (movements : ∀ parent ∈ parents, movement parent ≤ quarterRadius distance
      depth) :
    normSq (sample.source.area + BoundaryRibbon.area anchor sample.source.total) ≤
      512 * accuracy * (accuracy + target) + 64 * target ^ 2 + 16 * normSq anchor * (accuracy +
        target) := by
  have totalBound : normSq sample.source.total ≤ 2 * (accuracy + target) := by
    rw [sample.source_total]
    exact result.primitive_bound distance depth countEq movementLe movements
  have endpoint := (BoundaryRibbon.area_bound anchor sample.source.total).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct totalBound
      (Arithmetic.mul_nonneg_direct (by decide) (normSq_nonneg anchor)))
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (add_le_add (sample.paid distance depth distanceNonnegative countEq movementLe movements) endpoint) (by
        decide)).trans_eq (by ring1))

end PrimitiveSample
end Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveArea
