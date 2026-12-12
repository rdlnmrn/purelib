module
import Purelib.Curves.Hyperelliptic.Comparison.PreparedNestedPrimitiveComparison
import Purelib.Curves.Hyperelliptic.Integration.PreparedPrimitiveEquivalence
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Readings.SeededPrimitiveBounds
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Polynomial.Gaussian.Cell.Allowance
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Constant
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
public import Purelib.Integration.Rectangular.PathArea

import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedSubedgeRootQueries
public import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Integration

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction.Order

open Purelib.Integration.Polynomial.Gaussian

open Purelib.Data.Rat

@[expose] public section

/-!
# Sample bounds from retained patches and actual aggregate allowances

The fixed patch bounds the inverse polynomial at every refinement index.
Prepared-centre errors are charged through their actual weighted allowances,
so no uniform upper bound on individual descendant model errors is required.
-/

namespace Purelib.Curves.Hyperelliptic.Readings.PreparedDescendantSampleBounds.LocalRequest

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedSubedgeRootQueries (RootSubedge)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples

open Purelib.Data in
/-- The exact rational coordinate type. -/
private abbrev Coordinate := Fraction.Rational

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {parent : CenteredEdge curve differential} {target : Fraction.Rational}

section
open Purelib.Curves.Hyperelliptic
open Purelib.Data
/-- The retained patch's uniform sample-density ceiling from its numerator and inverse bounds. -/
def sampleDensity (request : LocalRequest parent count target) : Fraction.Rational :=
  2 * (request.request.numeratorBound * (SeededPrimitiveBounds.derivativeBounds
    request.neighborhood.base).inverseUpper +
    2 * request.request.numeratorBound * request.neighborhood.inverseErrorScale)

/-- The retained sample-density ceiling is nonnegative. -/
theorem sampleDensity_nonnegative (request : LocalRequest parent count target) : 0 ≤ sampleDensity request :=
  Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
    (Arithmetic.mul_nonneg_direct request.request.numerator_nonnegative
      (SeededPrimitiveBounds.derivativeBounds request.neighborhood.base).inverseUpper_positive.le)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
      request.request.numerator_nonnegative)
      request.neighborhood.inverseErrorScale_positive.le))

end

open Purelib.Curves.Hyperelliptic in
open Purelib.Approximation in
open Purelib.Data in
/-- Bound a descendant's actual center value using its original retained patch.

The density ceiling is fixed across refinement indices, while forty times the descendant's actual model-error allowance
pays the center discrepancy. -/
private theorem center_bound (localRequest : LocalRequest parent count target)
    {child : CenteredEdge curve differential} (relation : RootSubedge parent child) :
    normSq child.center.value ≤ sampleDensity localRequest + 40 * child.edge.modelErrorAllowance := by
  rcases localRequest with ⟨patch, neighborhood, neighborhoodEq, request, finishInside⟩
  subst neighborhood
  let retained : LocalRequest parent count target := ⟨patch, patch.neighborhood count, rfl, request, finishInside⟩
  have inside := Comparison.PreparedNestedPrimitiveComparison.LocalRequest.child_inside retained relation 0
    child.edge.baseInside
  let sample := Normalization.ContinuedInverseRoot.ContinuedNeighborhood.Point.acquire
    (patch.neighborhood count) (child.edge.point 0) inside
  let location := relation.location 0 child.edge.baseInside
  let equivalent := (relation.equivalent 0 child.edge.baseInside).symm.trans
    (patch.point_equivalent_at count location.fraction location.inside location.point_eq inside sample)
  have discrepancy := Integration.PreparedPrimitiveEquivalence.coefficient_center_le
    child.edge child.center sample inside request.index equivalent
  have numerator := request.numerator_le _ inside
  have inverse := (SeededPrimitiveBounds.derivativeBounds (patch.neighborhood count).base).value_le
    ((patch.neighborhood count).base.refine request.index) ((patch.neighborhood count).box_refines.contains inside)
  have coefficient := Arithmetic.mul_le_mul_direct numerator inverse
    (normSq_nonneg (((patch.neighborhood count).base.refine request.index).value.eval
    (child.edge.point 0))) request.numerator_nonnegative
  rw [← normSq_mul] at coefficient
  have inverseError := quarterRadius_le_scale
    (patch.neighborhood count).inverseErrorScale_positive.le request.index
  have discrepancyLe := discrepancy.trans (Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct
      numerator (by decide : (0 : Fraction.Rational) ≤ 2)) inverseError
      (quarterRadius_nonneg (patch.neighborhood count).inverseErrorScale_positive.le
        request.index)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2)
        request.numerator_nonnegative)) le_rfl)
  have estimate := Gaussian.Norm.Bounds.normSq_sub_le_via child.center.value
    ((differentialNumerator differential).eval (child.edge.point 0) *
      ((patch.neighborhood count).base.refine request.index).value.eval (child.edge.point 0)) 0
  rw [Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at estimate
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at estimate
  have reverse (first last : InverseRootPolynomial.Gaussian) : normSq (first - last) = normSq (last -
    first) := by
    rw [show first - last = -(last - first) by ring1, normSq_neg]
  rw [reverse child.center.value] at estimate
  exact (estimate.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct discrepancyLe coefficient)
    (by decide : (0 : Fraction.Rational) ≤ 2))).trans_eq (by unfold sampleDensity; ring1)

open Purelib.Curves.Hyperelliptic in
open Purelib.Integration in
open Purelib.Data in
/-- Bound a descendant's integral sample using its actual weighted allowance.

The estimate is density times movement plus five halves of the weighted allowance, including zero-displacement cells
without division by their movement. -/
theorem descendant_sample_bound (request : LocalRequest parent count target)
    {child : CenteredEdge curve differential} (relation : RootSubedge parent child) :
    normSq child.model.integralSample ≤ sampleDensity request * child.edge.pointMovement +
      (5 / 2) * child.model.weightedAllowance := by
  rw [Cell.Basic.CellModel.integralSample_constant
    child.model child.center.value rfl, normSq_mul]
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical child.model.displacement]
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct (center_bound request relation)
    (show 0 ≤ child.edge.pointMovement from Gaussian.Norm.Basic.normSq_nonneg _)
  have weighted : child.model.weightedAllowance = child.edge.pointMovement * (16 * child.edge.modelErrorAllowance) := by
    unfold CenteredEdge.model
      Cell.Basic.CellModel.weightedAllowance
      Cell.Basic.CellModel.displacement
        Integration.PreparedConstantModels.PreparedEdge.centeredModel
      Integration.PreparedConstantModels.PreparedEdge.pointMovement
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  exact bound.trans_eq (by
    rw [weighted, show (5 / 2 : Fraction.Rational) * (child.edge.pointMovement * (16 *
      child.edge.modelErrorAllowance)) =
      ((5 / 2) * 16) * child.edge.pointMovement * child.edge.modelErrorAllowance by ring1,
      show (5 / 2 : Fraction.Rational) * 16 = 40 by decide +kernel]
    ring1)

end Purelib.Curves.Hyperelliptic.Readings.PreparedDescendantSampleBounds.LocalRequest

namespace Purelib.Curves.Hyperelliptic.Readings.PreparedDescendantSampleBounds.PreparedPrimitiveChargeBounds

open Purelib.Curves.Hyperelliptic.Readings.PreparedDescendantSampleBounds.LocalRequest (sampleDensity
  descendant_sample_bound)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianNormSqSum)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedSubedgeRootQueries (RootSubedgeBlock RootSubedgeRefinement)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest RequestedParents)
open Integration.PreparedRefinementMovement (movementSum movementSum_nonnegative movementMass
  movementMass_eq)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

open Purelib.Data in
/-- The exact rational coordinate type. -/
private abbrev Coordinate := Fraction.Rational

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus} {target : Fraction.Rational}

open Purelib.Data in
/-- The maximum retained sample-density ceiling over the original parent requests, with zero for an empty list. -/
def sampleDensityMaximum : {parents : List (CenteredEdge curve differential)} → RequestedParents count target parents →
  Fraction.Rational
  | _, .nil => 0
  | _, .cons head tail => max (sampleDensity head) (sampleDensityMaximum tail)

/-- The maximum retained sample-density ceiling is nonnegative. -/
theorem sampleDensityMaximum_nonnegative : ∀ {parents : List (CenteredEdge curve differential)}
    (requests : RequestedParents count target parents), 0 ≤ sampleDensityMaximum requests
  | _, .nil => le_rfl
  | _, .cons _ tail => (sampleDensityMaximum_nonnegative tail).trans (Basic.le_max_right _ _)

section
open Purelib.Curves.Hyperelliptic
open Purelib.Integration
open Purelib.Data
/-- Sum the descendant sample bounds within one original parent's retained root-subedge block. -/
private theorem block_samples_le {parent : CenteredEdge curve differential} (request : LocalRequest parent count target)
    {children : List (CenteredEdge curve differential)} (roots : RootSubedgeBlock parent children) :
    gaussianNormSqSum (Rectangular.PathArea.increments (PathModel.mk
      (children.map CenteredEdge.model))) ≤
      sampleDensity request * movementSum children +
        (5 / 2) * (PathModel.mk (children.map CenteredEdge.model)).totalWeightedAllowance
          := by
  induction roots with
  | nil =>
    change (0 : Fraction.Rational) ≤ _ * 0 + (5 / 2) * 0; rw [Fraction.Field.mul_zero_direct,
      Fraction.Field.mul_zero_direct, _root_.zero_add]
  | cons head tail ih =>
      exact (Arithmetic.add_le_add_direct (descendant_sample_bound request head) ih).trans_eq (by
        simp only [movementSum, List.map_cons, PathModel.totalWeightedAllowance_cons]
        ring1)

/-- The sum of squared samples splits over the exact concatenated child lists. -/
private theorem samples_append (first last : List (CenteredEdge curve differential)) :
    gaussianNormSqSum (Rectangular.PathArea.increments (PathModel.mk
      ((first ++ last).map CenteredEdge.model))) =
      gaussianNormSqSum (Rectangular.PathArea.increments (PathModel.mk
        (first.map CenteredEdge.model))) +
        gaussianNormSqSum (Rectangular.PathArea.increments
          (PathModel.mk (last.map CenteredEdge.model))) := by
  induction first with
  | nil =>
      change gaussianNormSqSum (Rectangular.PathArea.increments
        (PathModel.mk (last.map CenteredEdge.model))) =
        0 + gaussianNormSqSum (Rectangular.PathArea.increments
          (PathModel.mk (last.map CenteredEdge.model)))
      rw [_root_.zero_add]
  | cons child first ih =>
      change normSq child.model.integralSample +
        gaussianNormSqSum (Rectangular.PathArea.increments
          (PathModel.mk ((first ++ last).map CenteredEdge.model))) = _
      rw [ih]
      change _ = (normSq child.model.integralSample +
        gaussianNormSqSum (Rectangular.PathArea.increments
          (PathModel.mk (first.map CenteredEdge.model)))) +
          gaussianNormSqSum (Rectangular.PathArea.increments
            (PathModel.mk (last.map CenteredEdge.model)))
      ring1

end

open Purelib.Integration in
open Purelib.Data in
/-- The movement-and-weighted-allowance budget is additive over concatenated child lists. -/
private theorem budget_append (density : Fraction.Rational) (first last : List (CenteredEdge curve differential)) :
    density * movementSum (first ++ last) + (5 / 2) * (PathModel.mk ((first ++ last).map
      CenteredEdge.model)).totalWeightedAllowance =
      (density * movementSum first + (5 / 2) * (PathModel.mk (first.map
        CenteredEdge.model)).totalWeightedAllowance) +
        (density * movementSum last + (5 / 2) * (PathModel.mk (last.map
          CenteredEdge.model)).totalWeightedAllowance) := by
  induction first with
  | nil =>
      simp only [-eq_self, -iff_self, List.nil_append, List.map_nil, movementSum,
        PathModel.totalWeightedAllowance_eq_foldr, List.foldr_nil,
        Fraction.Field.mul_zero_direct, _root_.zero_add]
      rfl
  | cons child first ih =>
      simp only [List.cons_append, List.map_cons, PathModel.totalWeightedAllowance_cons]
      change density * (child.edge.pointMovement + movementSum (first ++ last)) +
        (5 / 2) * (child.model.weightedAllowance + (PathModel.mk ((first ++ last).map
          CenteredEdge.model)).totalWeightedAllowance) =
        (density * (child.edge.pointMovement + movementSum first) +
          (5 / 2) * (child.model.weightedAllowance + (PathModel.mk (first.map
            CenteredEdge.model)).totalWeightedAllowance)) +
        (density * movementSum last + (5 / 2) * (PathModel.mk (last.map
          CenteredEdge.model)).totalWeightedAllowance)
      calc
        _ = density * child.edge.pointMovement + (5 / 2) * child.model.weightedAllowance +
          (density * movementSum (first ++ last) + (5 / 2) *
            (PathModel.mk ((first ++ last).map
              CenteredEdge.model)).totalWeightedAllowance) := by ring1
        _ = _ := by rw [ih]; ring1

open Purelib.Curves.Hyperelliptic
open Purelib.Integration
open Purelib.Data
/-- Bound all actual descendant samples by a common density ceiling and their retained weighted allowances. -/
private theorem samples_le : ∀ {parents children : List (CenteredEdge curve differential)}
    (requests : RequestedParents count target parents) (_refinement : RootSubedgeRefinement parents children)
    {density : Fraction.Rational}, sampleDensityMaximum requests ≤ density →
    gaussianNormSqSum (Rectangular.PathArea.increments (PathModel.mk
      (children.map CenteredEdge.model))) ≤
      density * movementSum children + (5 / 2) * (PathModel.mk (children.map
        CenteredEdge.model)).totalWeightedAllowance
  | _, _, .nil, .nil, _, _ => by
      change (0 : Fraction.Rational) ≤ _ * 0 + (5 / 2) * 0; rw [Fraction.Field.mul_zero_direct,
        Fraction.Field.mul_zero_direct, _root_.zero_add]
  | _, _, .cons head tail, .cons (block := block) _ roots remaining, _, upper => by
      rw [samples_append, budget_append]
      exact Arithmetic.add_le_add_direct
        ((block_samples_le head roots).trans (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_right_direct ((Basic.le_max_left _ _).trans
            upper) (movementSum_nonnegative block)) le_rfl))
        (samples_le tail remaining ((Basic.le_max_right _ _).trans upper))

/-- Bound the count-weighted sample mass of the actual descendant bank.

The original request maximum multiplies the actual movement mass, and five halves of the scheduler's retained aggregate
allowance pays all center errors. -/
theorem refinement_sample_mass_bound {parents children : List (CenteredEdge curve differential)}
    (requests : RequestedParents count target parents) (refinement : RootSubedgeRefinement parents children) :
    (children.length : Fraction.Rational) * gaussianNormSqSum (Rectangular.PathArea.increments
      (PathModel.mk (children.map CenteredEdge.model))) ≤
      sampleDensityMaximum requests * movementMass children +
        (5 / 2) * (PathModel.mk (children.map CenteredEdge.model)).aggregateAllowance :=
          by
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (samples_le requests refinement le_rfl)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le children.length))).trans_eq (by
      rw [movementMass_eq, PathModel.aggregateAllowance]
      dsimp only [PathModel.cells]
      rw [Data.List.Map.length_map]
      ring1)

end Purelib.Curves.Hyperelliptic.Readings.PreparedDescendantSampleBounds.PreparedPrimitiveChargeBounds
