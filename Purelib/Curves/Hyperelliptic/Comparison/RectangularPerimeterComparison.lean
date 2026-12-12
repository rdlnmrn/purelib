module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Paths.RectangularHorizontalTraceLengths
import Purelib.Curves.Hyperelliptic.Paths.RectangularVerticalTraceLengths
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

import Purelib.Integration.Path.NoisyPathArea
public import Purelib.Curves.Hyperelliptic.Integration.RectangularPerimeterLengths
import Purelib.Integration.Path.WeightedPathComparison
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedVerticalSideTrace
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Path.JoinedTrace
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Curves.Hyperelliptic.Paths.RectangularMatchedSideTrace
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter

public section

/-! Full source-area comparisons on the actual retained perimeter traces.
Geometric length and zero-length owner junctions use their existing caches.
The endpoint discrepancy is paid from the same increment bounds, without
assuming coordinate or root closure. -/
namespace Purelib.Curves.Hyperelliptic.Comparison.RectangularPerimeterComparison
open Purelib.Approximation.InverseRootPolynomial (Box)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces (PerimeterTraces)
open Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter (Centered)
open Purelib.Curves.Hyperelliptic.Integration.RectangularPerimeterLengths (Lengths)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Integration.Periods.CenteredBilinearPath (Coordinate Sample)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {columns rows : Nat} {geometry : Geometry columns rows} {cuts : GridCuts geometry} {box : Box}
  {mesh : ObservationMesh cuts box} {traces : PerimeterTraces mesh}
  {values : Fin (columns + 1) → Fin (rows + 1) → Canonical → PrimitivePoint}

section
open Purelib.Data.Gaussian
open Purelib.Integration.Path
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Paths
open Purelib.Curves.Hyperelliptic.Readings
/-- The retained bottom centered area approximates the supplied source area using the original box's horizontal width.

Pointwise centered accuracy and separate increment bounds for both exact sample words use the same retained lengths and
error budget. The squared difference is bounded by forty times error, the density factor and the square of the sum of
length and allowance. -/
theorem bottom_geometric_comparison (samples : Centered traces values) (lengths : Lengths traces)
    {sourceValues : Fin (traces.bottom.vertices.rest.length + 1) → PrimitivePoint} (source : Sample sourceValues)
    {allowance error density : Coordinate} (budget : LengthErrorBudget traces.bottom.vertices.rest.length
      allowance)
    (errorNonnegative : 0 ≤ error) (densityNonnegative : 0 ≤ density)
    (accurate : ∀ vertex, Bounded ((samples.bottom.centered vertex).sub
      (source.centered vertex)) error)
    (increments : ∀ edge : Fin traces.bottom.vertices.rest.length,
      Bounded ((traces.bottom.leftValue values (traces.bottom.vertices.indexed
        edge.succ)).sub
        (traces.bottom.leftValue values (traces.bottom.vertices.indexed edge.castSucc)))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.bottom.point (traces.bottom.vertices.indexed edge.succ) -
            traces.bottom.point (traces.bottom.vertices.indexed edge.castSucc))))
    (sourceIncrements : ∀ edge : Fin traces.bottom.vertices.rest.length,
      Bounded ((sourceValues edge.succ).sub (sourceValues edge.castSucc))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.bottom.point (traces.bottom.vertices.indexed edge.succ) -
            traces.bottom.point (traces.bottom.vertices.indexed edge.castSucc)))) :
    normSq (samples.bottom.centeredArea - source.centeredArea) ≤
      40 * error * (4 * density + 3) * (box.xUpper - box.xLower + allowance)^2 := by
  have estimate := WeightedPathComparison.LengthErrorBudget.centered_full_comparison budget samples.bottom source
    lengths.bottom.values
    errorNonnegative densityNonnegative lengths.bottom.nonnegative accurate
    (fun edge => by
      have bound := increments edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularHorizontalTraceLengths.length_movement traces.bottom lengths.bottom edge] at bound
      exact bound)
    (fun edge => by
      have bound := sourceIncrements edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularHorizontalTraceLengths.length_movement traces.bottom lengths.bottom edge] at bound
      exact bound)
  rw [← lengths.bottom.total_eq, Lengths.bottom_total lengths] at estimate
  exact estimate

/-- The retained top centered area approximates the supplied source area using the original box's horizontal width.

Pointwise centered accuracy and separate increment bounds for both exact sample words use the same retained lengths and
error budget. The squared difference is bounded by forty times error, the density factor and the square of the sum of
length and allowance. -/
theorem top_geometric_comparison (samples : Centered traces values) (lengths : Lengths traces)
    {sourceValues : Fin (traces.top.vertices.rest.length + 1) → PrimitivePoint} (source : Sample sourceValues)
    {allowance error density : Coordinate} (budget : LengthErrorBudget traces.top.vertices.rest.length
      allowance)
    (errorNonnegative : 0 ≤ error) (densityNonnegative : 0 ≤ density)
    (accurate : ∀ vertex, Bounded ((samples.top.centered vertex).sub (source.centered
      vertex)) error)
    (increments : ∀ edge : Fin traces.top.vertices.rest.length,
      Bounded ((traces.top.leftValue values (traces.top.vertices.indexed
        edge.succ)).sub
        (traces.top.leftValue values (traces.top.vertices.indexed edge.castSucc)))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.top.point (traces.top.vertices.indexed edge.succ) -
            traces.top.point (traces.top.vertices.indexed edge.castSucc))))
    (sourceIncrements : ∀ edge : Fin traces.top.vertices.rest.length,
      Bounded ((sourceValues edge.succ).sub (sourceValues edge.castSucc))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.top.point (traces.top.vertices.indexed edge.succ) -
            traces.top.point (traces.top.vertices.indexed edge.castSucc)))) :
    normSq (samples.top.centeredArea - source.centeredArea) ≤
      40 * error * (4 * density + 3) * (box.xUpper - box.xLower + allowance)^2 := by
  have estimate := WeightedPathComparison.LengthErrorBudget.centered_full_comparison budget samples.top source
    lengths.top.values
    errorNonnegative densityNonnegative lengths.top.nonnegative accurate
    (fun edge => by
      have bound := increments edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularHorizontalTraceLengths.length_movement traces.top lengths.top edge] at bound
      exact bound)
    (fun edge => by
      have bound := sourceIncrements edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularHorizontalTraceLengths.length_movement traces.top lengths.top edge] at bound
      exact bound)
  rw [← lengths.top.total_eq, Lengths.top_total lengths] at estimate
  exact estimate

/-- The retained left centered area approximates the supplied source area using the original box's vertical height.

Pointwise centered accuracy and separate increment bounds for both exact sample words use the same retained lengths and
error budget. The squared difference is bounded by forty times error, the density factor and the square of the sum of
length and allowance. -/
theorem left_geometric_comparison (samples : Centered traces values) (lengths : Lengths traces)
    {sourceValues : Fin (traces.left.vertices.rest.length + 1) → PrimitivePoint} (source : Sample sourceValues)
    {allowance error density : Coordinate} (budget : LengthErrorBudget traces.left.vertices.rest.length
      allowance)
    (errorNonnegative : 0 ≤ error) (densityNonnegative : 0 ≤ density)
    (accurate : ∀ vertex, Bounded ((samples.left.centered vertex).sub
      (source.centered vertex)) error)
    (increments : ∀ edge : Fin traces.left.vertices.rest.length,
      Bounded ((traces.left.leftValue values (traces.left.vertices.indexed
        edge.succ)).sub
        (traces.left.leftValue values (traces.left.vertices.indexed edge.castSucc)))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.left.point (traces.left.vertices.indexed edge.succ) -
            traces.left.point (traces.left.vertices.indexed edge.castSucc))))
    (sourceIncrements : ∀ edge : Fin traces.left.vertices.rest.length,
      Bounded ((sourceValues edge.succ).sub (sourceValues edge.castSucc))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.left.point (traces.left.vertices.indexed edge.succ) -
            traces.left.point (traces.left.vertices.indexed edge.castSucc)))) :
    normSq (samples.left.centeredArea - source.centeredArea) ≤
      40 * error * (4 * density + 3) * (box.yUpper - box.yLower + allowance)^2 := by
  have estimate := WeightedPathComparison.LengthErrorBudget.centered_full_comparison budget samples.left source
    lengths.left.values
    errorNonnegative densityNonnegative lengths.left.nonnegative accurate
    (fun edge => by
      have bound := increments edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularVerticalTraceLengths.length_movement traces.left lengths.left edge] at bound
      exact bound)
    (fun edge => by
      have bound := sourceIncrements edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularVerticalTraceLengths.length_movement traces.left lengths.left edge] at bound
      exact bound)
  rw [← lengths.left.total_eq, Lengths.left_total lengths] at estimate
  exact estimate

/-- The retained right centered area approximates the supplied source area using the original box's vertical height.

Pointwise centered accuracy and separate increment bounds for both exact sample words use the same retained lengths and
error budget. The squared difference is bounded by forty times error, the density factor and the square of the sum of
length and allowance. -/
theorem right_geometric_comparison (samples : Centered traces values) (lengths : Lengths traces)
    {sourceValues : Fin (traces.right.vertices.rest.length + 1) → PrimitivePoint} (source : Sample sourceValues)
    {allowance error density : Coordinate} (budget : LengthErrorBudget traces.right.vertices.rest.length
      allowance)
    (errorNonnegative : 0 ≤ error) (densityNonnegative : 0 ≤ density)
    (accurate : ∀ vertex, Bounded ((samples.right.centered vertex).sub
      (source.centered vertex)) error)
    (increments : ∀ edge : Fin traces.right.vertices.rest.length,
      Bounded ((traces.right.leftValue values (traces.right.vertices.indexed
        edge.succ)).sub
        (traces.right.leftValue values (traces.right.vertices.indexed edge.castSucc)))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.right.point (traces.right.vertices.indexed edge.succ) -
            traces.right.point (traces.right.vertices.indexed edge.castSucc))))
    (sourceIncrements : ∀ edge : Fin traces.right.vertices.rest.length,
      Bounded ((sourceValues edge.succ).sub (sourceValues edge.castSucc))
        (3 * budget.tolerance + 4 * density * normSq
          (traces.right.point (traces.right.vertices.indexed edge.succ) -
            traces.right.point (traces.right.vertices.indexed edge.castSucc)))) :
    normSq (samples.right.centeredArea - source.centeredArea) ≤
      40 * error * (4 * density + 3) * (box.yUpper - box.yLower + allowance)^2 := by
  have estimate := WeightedPathComparison.LengthErrorBudget.centered_full_comparison budget samples.right source
    lengths.right.values
    errorNonnegative densityNonnegative lengths.right.nonnegative accurate
    (fun edge => by
      have bound := increments edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularVerticalTraceLengths.length_movement traces.right lengths.right edge] at bound
      exact bound)
    (fun edge => by
      have bound := sourceIncrements edge
      simp only [Norm.Basic.normSq_eq_canonical] at bound
      rw [RectangularVerticalTraceLengths.length_movement traces.right lengths.right edge] at bound
      exact bound)
  rw [← lengths.right.total_eq, Lengths.right_total lengths] at estimate
  exact estimate

end

end Purelib.Curves.Hyperelliptic.Comparison.RectangularPerimeterComparison
