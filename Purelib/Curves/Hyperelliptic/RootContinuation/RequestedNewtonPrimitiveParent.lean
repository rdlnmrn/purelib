module
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedIncrements
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Roots.State.Raw

import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.Readings.PreparedPairedPrimitiveRequests
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveAreaReadback
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPrimitiveIncrementArea
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Roots.Newton.Band.Basic
import Purelib.Curves.Hyperelliptic.Integration.PreparedPairedModelAccuracy
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedVertices
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Integration.PreparedModelAccuracy
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Periods
open Purelib.Integration.Readings

open Purelib.Data.Rat.Fraction.Order

public section

/-! A positive request pays the full local primitive-versus-Newton area. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParent

open Purelib
open Purelib.Data.Rat
open Purelib.Roots.Newton.Band
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedPrimitives.Request (PrimitiveComparison)
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedParent (PairedBoundaryParent)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential other :
  Differential genus}
  {ambient : Geometry.Rational.Box} {current : Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Fraction.Rational} {request : PreparedBandRequest fixed target} {parent : CenteredEdge
    curve differential}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- A paired parent whose original area and both endpoint comparisons meet one target.

The record retains its exact paired refinement, common model index and distinct primitive comparisons with
three separate paid inequalities. -/
structure RequestedPrimitiveParent (request : PreparedBandRequest fixed target)
    (parent : CenteredEdge curve differential) (other : Differential genus) (count : Nat)
    (areaTarget : Fraction.Rational) where
  /-- The retained paired boundary parent refinement. -/
  paired : PairedBoundaryParent request parent other
  /-- The shared primitive model index for both differential rows. -/
  index : Nat
  /-- The first differential row's primitive comparison at that index. -/
  first : PrimitiveComparison paired.refinement.first count index
  /-- The second differential row's primitive comparison at that index. -/
  second : PrimitiveComparison paired.refinement.second count index
  /-- The primitive-versus-numerical local trace area error meets the retained area target. -/
  area_le : normSq (CenteredBilinearPath.area
      (fun vertex : Fin ((PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired).length + 1) =>
        paired.primitiveVertex first second vertex.val) -
    PairedIncrementArea.traceArea PrimitivePoint.zero
      (PreparedNewtonPairedIncrements.PairedBoundaryParent.increments paired)) ≤ areaTarget
  /-- The first row's endpoint comparison bound meets the retained area target. -/
  first_bound_le : first.comparison.bound ≤ areaTarget
  /-- The second row's endpoint comparison bound meets the retained area target. -/
  second_bound_le : second.comparison.bound ≤ areaTarget

open Purelib.Approximation.Rational in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Prepare an original paired parent paying both area and endpoint errors.

The retained density and parent movement define an area-plus-endpoint weight; a positive unit-capped allowance selects
the shared primitive request and keeps the original patch, boundary and properness witnesses. -/
@[expose] def RequestedPrimitiveParent.build (request : PreparedBandRequest fixed target)
    (parent : CenteredEdge curve differential) (other : Differential genus)
    (otherProfile : DifferentialProfile profile other.exponent)
    (boundary : PreparedBoundarySegments.ParentOnBoundary parent request.sample.output.box)
    (patch : PreparedPatch parent) (count : Nat)
    (finishInside : (patch.neighborhood count).box.Contains (parent.edge.point 1))
    (proper : parent.edge.left.parameter < parent.edge.request.endpoint.parameter)
    (areaTarget : Fraction.Rational) (positive : 0 < areaTarget) :
    RequestedPrimitiveParent request parent other count areaTarget := by
  let density := PreparedNewtonBandSamples.Sample.preparedDensity request.sample fixed request.error +
    PreparedNewtonBandSamples.Sample.preparedDensity request.sample otherProfile request.error
  let movement := PreparedPrimitiveRequests.movement parent
  have densityNonnegative : 0 ≤ density := add_nonneg
    (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative request.sample fixed request.errorPositive.le)
    (PreparedNewtonBandSamples.Sample.preparedDensity_nonnegative request.sample otherProfile request.errorPositive.le)
  have movementSquaredNonnegative : 0 ≤ movement^2 :=
    Arithmetic.pow_nonneg_direct (PreparedPrimitiveRequests.movement_nonnegative parent) 2
  let areaWeight := 32 * (density + 1) * movement^2
  have areaWeightNonnegative : 0 ≤ areaWeight := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (add_nonneg densityNonnegative (by decide)))
      movementSquaredNonnegative
  let weight := areaWeight + movement
  have movementNonnegative : 0 ≤ movement := PreparedPrimitiveRequests.movement_nonnegative parent
  have weightNonnegative : 0 ≤ weight := add_nonneg areaWeightNonnegative movementNonnegative
  let allowance := min (1 : Fraction.Rational) (Budget.Weighted.allowance areaTarget weight)
  have allowancePositive : 0 < allowance := Basic.lt_min (by decide)
    (Budget.Weighted.allowance_positive positive weightNonnegative)
  have allowanceSmall : allowance ≤ 1 := Basic.min_le_left _ _
  have allowancePaid : weight * allowance ≤ areaTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _)
      weightNonnegative).trans
      (Budget.Weighted.mul_allowance_le positive.le weightNonnegative)
  have areaAllowancePaid : areaWeight * allowance ≤ areaTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (le_add_of_nonneg_right movementNonnegative) allowancePositive.le).trans allowancePaid
  have endpointAllowancePaid : allowance * movement ≤ areaTarget := by
    rw [Fraction.Field.mul_comm]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (le_add_of_nonneg_left areaWeightNonnegative) allowancePositive.le).trans allowancePaid
  let selected := PreparedPairedPrimitiveRequests.PaidPrimitivePair.build parent other patch count finishInside proper
    request.error allowance request.errorPositive allowancePositive
  let paired : PairedBoundaryParent request parent other := ⟨boundary, selected.shared⟩
  let first := selected.first
  let second := selected.second
  let error := max (0 : Fraction.Rational) (max first.errorDensity second.errorDensity)
  have errorNonnegative : 0 ≤ error := Basic.le_max_left _ _
  have errorLe : error ≤ allowance := Basic.max_le allowancePositive.le
    (Basic.max_le selected.firstPaid selected.secondPaid)
  have estimate := paired.primitive_vertex_area_error_le otherProfile first second
  have factorLe : 2 * (density + error) ≤ 2 * (density + 1) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add (le_refl density) (errorLe.trans
      allowanceSmall)) (by decide)
  have productLe : 16 * error * (2 * (density + error)) ≤ 16 * allowance * (2 * (density + 1)) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct factorLe
      (Arithmetic.mul_nonneg_direct (by decide +kernel) errorNonnegative)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct errorLe (by decide +kernel))
        (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg densityNonnegative (by decide))))
  have paid : 16 * error * (2 * (density + error)) * movement^2 ≤ areaTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct productLe movementSquaredNonnegative).trans
      ((show 16 * allowance * (2 * (density + 1)) * movement^2 = areaWeight * allowance by
          dsimp only [areaWeight, -eq_self, -iff_self];
          ring1).le.trans areaAllowancePaid)
  have firstEndpoint : first.comparison.bound ≤ areaTarget := by
    rw [first.bound_eq_density]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct selected.firstPaid
      movementNonnegative).trans endpointAllowancePaid
  have secondEndpoint : second.comparison.bound ≤ areaTarget := by
    rw [second.bound_eq_density]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct selected.secondPaid
      movementNonnegative).trans endpointAllowancePaid
  exact ⟨paired, selected.index, first, second, estimate.trans paid, firstEndpoint, secondEndpoint⟩

end Purelib.Curves.Hyperelliptic.RootContinuation.RequestedNewtonPrimitiveParent
