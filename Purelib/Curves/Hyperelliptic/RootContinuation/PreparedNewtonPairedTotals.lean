module
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Roots.Newton.NewtonBandBounds
import Purelib.Roots.Newton.NewtonBandDifferentials
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedBank
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSide
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Data.Rat.Fraction
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.DyadicCount
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.UniformPreparedBoundarySegments
import Purelib.Roots.State.Raw

import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedBudget
import Purelib.Roots.Newton.Band.Basic
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring

open Purelib.Integration.Readings

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data

public section

/-! Actual paired side totals use the same subdivision-independent budget. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Roots.Newton.Band
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples (PreparedBandRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples.Sample (preparedDensity
  preparedDensity_nonnegative)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedBank (PairedBoundaryParents)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedSide (PairedBoundarySide)
open Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonPairedBudget (PairedBandSelection)
open Purelib.Roots.Newton.NewtonBandBounds (Profile)
open Purelib.Roots.Newton.NewtonBandDifferentials (DifferentialProfile)
open Purelib.Integration.Readings.PreparedPrimitiveRequests (movement)
open Purelib.Integration.Path.PairedIncrementArea (total total_bound)
open Purelib.Integration.Path.PairedAreaBlocks (total_flatten)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Paths.PreparedBoundarySegments (ParentOnBoundary)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {ambient : Purelib.Geometry.Rational.Box} {current : Purelib.Roots.State.Raw.RawWindingState
    curve.polynomial ambient}
  {profile : Profile curve.squarefree current.box} {fixed : DifferentialProfile profile differential.exponent}
  {target : Purelib.Data.Rat.Fraction.Rational}

open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)

open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)

namespace PreparedNewtonPairedBank.PairedBoundaryParents
variable {request : PreparedBandRequest fixed target} {other :
  Differential genus}

open Purelib.Approximation.Rational in
open Purelib.Data.List in
open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Bound the total of the retained paired increment blocks by their joint density.

For the original dyadic parent count and quarter-radius movement bounds, transports the block totals through flattening
and cancels the exact dyadic count factor. -/
theorem total_density_bound
  {parents : List (CenteredEdge curve differential)}
    (bank : PairedBoundaryParents request other parents) (otherProfile : DifferentialProfile profile other.exponent)
    (movement : Fraction.Rational) (depth : Nat) (nonnegative : 0 ≤ movement) (count : parents.length = 2 ^ depth)
    (movements : ∀ parent ∈ parents,
      PreparedPrimitiveRequests.movement parent ≤ quarterRadius movement depth) :
    Bounded (PairedIncrementArea.total bank.incrementBlocks.flatten)
      ((preparedDensity request.sample fixed request.error +
        preparedDensity request.sample otherProfile request.error) * movement) := by
  rw [PairedAreaBlocks.total_flatten]
  let density := preparedDensity request.sample fixed request.error + preparedDensity request.sample otherProfile
    request.error
  have densityNonnegative : 0 ≤ density := add_nonneg
    (preparedDensity_nonnegative request.sample fixed request.errorPositive.le)
    (preparedDensity_nonnegative request.sample otherProfile request.errorPositive.le)
  have bound := PairedIncrementArea.total_bound
    (Fraction.Order.Arithmetic.mul_nonneg_direct densityNonnegative
      (quarterRadius_nonneg nonnegative depth))
    (values := bank.incrementBlocks.map PairedIncrementArea.total)
    (fun value member => by
      obtain ⟨block, inBlocks, rfl⟩ := Map.mem_map.mp member
      exact (bank.block_bounds otherProfile movements block inBlocks).2)
    (count := 2 ^ depth) (by rw [List.Map.length_map, bank.incrementBlocks_length, count])
  have cancel : (((2 ^ depth : Nat) : Fraction.Rational)^2 * (density * quarterRadius movement depth)) =
    density * movement := by
    calc
      _ = density * (((2 ^ depth : Nat) : Fraction.Rational) *
        (((2 ^ depth : Nat) : Fraction.Rational) * quarterRadius movement depth)) := by ring1
      _ = _ := by rw [Geometric.DyadicCount.dyadic_count_cancel]
  rwa [cancel] at bound

end PreparedNewtonPairedBank.PairedBoundaryParents
namespace PreparedNewtonPairedSide.PairedBoundarySide
variable {request : PreparedBandRequest fixed target} {other :
  Differential genus} {start finish :
  Purelib.Data.Gaussian.Basic.Canonical}
  {segment : Purelib.Polynomial.Geometry.ClearPath.ClearSegment curve.polynomial request.sample.output.box start finish}
  {within : segment.WithinAmbient} {owner : Owner (curve.polynomial.eval start)} {sheet : Fin 2}

open Purelib.Data.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Bound a paired side summary total by joint density and endpoint movement.

Uses the actual covered mesh depth, parent count and movement certificates together with the summary total readback. -/
theorem total_density_bound (side :
  PairedBoundarySide request other segment within owner sheet)
    (otherProfile : DifferentialProfile profile other.exponent) :
    Bounded side.summary.totalValue ((preparedDensity request.sample fixed request.error +
      preparedDensity request.sample otherProfile request.error) * Data.Gaussian.Norm.Basic.normSq (finish - start)) :=
        by
  rw [side.summary.total_eq]
  exact side.refined.total_density_bound otherProfile _ side.covered.mesh.depth
    (Norm.Basic.normSq_nonneg _)
    (side.covered.parents_length.trans side.covered.mesh.edgeCount_eq)
    (fun _ member => by
      simpa only [PreparedPrimitiveRequests.movement,
        Norm.Basic.normSq_eq_canonical] using
        (UniformPreparedBoundarySegments.CoveredSegment.parent_movement side.covered member).le)

end PreparedNewtonPairedSide.PairedBoundarySide
namespace PreparedNewtonPairedBudget.PairedBandSelection
variable {other : Differential genus} {right : DifferentialProfile
  profile other.exponent} {radius : Purelib.Data.Rat.Fraction.Rational}
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Polynomial in
/-- The retained paired side total fits the selected target in both components.

Combines the actual endpoint containment and band diagonal bound with the joint density payment, preserving the cached
summary. -/
theorem side_total_bound
  (selection : PairedBandSelection fixed right target radius)
    {start finish : Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment curve.polynomial selection.sample.output.box start finish}
    {within : segment.WithinAmbient}
    {owner : Owner (curve.polynomial.eval start)} {sheet : Fin 2}
    (side : PairedBoundarySide selection.sourceRequest other segment within owner sheet) :
    Bounded side.summary.totalValue target := by
  have firstInside : selection.sample.output.box.Contains start := by
    simpa only [Geometry.ClearPath.ClearSegment.pointAt_zero] using segment.pointAt_contains within 0 (by decide)
  have lastInside : selection.sample.output.box.Contains finish := by
    simpa only [Geometry.ClearPath.ClearSegment.pointAt_one] using segment.pointAt_contains within 1 (by decide)
  have movement := (selection.sample.output.box.normSq_sub_le_diagonalSq lastInside firstInside).trans
    (selection.sample.output.band.diagonalSq_le selection.sample.output.radiusPositive)
  have nonnegative := add_nonneg
    (preparedDensity_nonnegative selection.sample fixed selection.errorPositive.le)
    (preparedDensity_nonnegative selection.sample right selection.errorPositive.le)
  have paid := (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct movement nonnegative).trans
    selection.densities_paid
  have estimate := side.total_density_bound right
  exact ⟨estimate.1.trans paid, estimate.2.trans paid⟩

end PreparedNewtonPairedBudget.PairedBandSelection
end Purelib.Curves.Hyperelliptic.RootContinuation
