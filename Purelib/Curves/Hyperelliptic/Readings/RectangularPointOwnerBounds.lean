module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.RectangularPrimitiveOverlap

import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Topology.Grid.Signs
public import Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings

open Purelib.Integration.Rectangular

public section

/-! Compare a cached point owner with any containing cell of the same bank. -/
namespace Purelib.Curves.Hyperelliptic.Readings.RectangularPointOwnerBounds
open Purelib.Approximation.InverseRootPolynomial
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (RegionClearance PrimitiveOverlapBounds)
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry Bank Transitions)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveGluing (PrimitiveAnchors)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {polynomial numerator : Polynomial} {ambient : Box} {clearance : RegionClearance polynomial ambient}
  {bounds : PrimitiveOverlapBounds clearance numerator} {columns rows count : Nat} {target : Coordinate}
  {geometry : Geometry columns rows} {bank : Bank polynomial geometry}

open Purelib.Curves.Hyperelliptic in
open Purelib.Topology in
open Purelib.Data in
open Purelib.LinearAlgebra in
/-- Compare a cached point reading with any containing cell of its oriented model bank.

When all cells refine the same clear ambient region, the squared difference is at most four times the primitive
request's global bound. -/
theorem point_cell_bound (request : GridPrimitiveAccuracy bounds columns target)
    {transitions : Transitions (bank.refine request.index)} {gauge : Grid.Signs.Gauge transitions.flatGrid}
    {primitives : Primitives (RectangularSheetGauge.Transitions.oriented transitions gauge) numerator} {anchors
      : PrimitiveAnchors primitives}
    {offsets : LinearAlgebra.Grid.Offsets anchors.edges} {points : Fin count → Gaussian}
    (readings : PointReadings anchors offsets points)
    (refines : ∀ column row, (geometry.box column row).Refines ambient)
    (vertex : Fin count) (column : Fin (columns + 1)) (row : Fin (rows + 1))
    (inside : (geometry.box column row).Contains (points vertex)) :
    Data.Gaussian.Norm.Basic.normSq (readings.values vertex - anchors.alignedValue offsets column row (points
      vertex)) ≤ 4 * request.globalBound := by
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  have owned : (geometry.box (readings.owners vertex).column (readings.owners vertex).row).Contains (points vertex) :=
    readings.point_eq vertex ▸ (readings.owners vertex).contains
  rw [readings.value_eq, readings.point_eq]
  exact RectangularPrimitiveAccuracy.GridPrimitiveAccuracy.overlap_bound request anchors offsets refines _ _
    _ _ owned inside

end Purelib.Curves.Hyperelliptic.Readings.RectangularPointOwnerBounds
