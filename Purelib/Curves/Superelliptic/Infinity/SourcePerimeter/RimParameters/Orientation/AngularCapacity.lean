module

public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.ChartCapacity
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The common angular capacity of the original reciprocal charts -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.List.Maximum (nonnegativeMaximum le_nonnegativeMaximum_of_mem)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Energy.AffineTriangle (inversePowerChartCapacity)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The original ambient quadrance floor used by the native reciprocal endpoint observations. -/
@[expose] public def angularQuadranceFloor
    (grid : BoundaryGrid retained neighborhoods higher movementStart) : Rational :=
  min 1 (grid.framed.bank.ambient.normSqBound⁻¹ / 4)

/-- The original retained ambient boundary gives a strictly positive reciprocal quadrance floor. -/
public theorem angularQuadranceFloor_pos
    (grid : BoundaryGrid retained neighborhoods higher movementStart) : 0 < grid.angularQuadranceFloor := by
  let source : Fin grid.sources.positions.length :=
    ⟨0, grid.sources.keys_positive.trans_eq grid.sources.positions_length.symm⟩
  have ambient : 0 < grid.framed.bank.ambient.normSqBound := grid.occurrences.upper_positive source .first
  exact Basic.lt_min (by decide) (Field.div_pos_direct (Field.inv_pos_direct ambient) (by decide))

/-- Bound the actual original affine point at any unit clock by the unchanged ambient box. -/
public theorem sourcePoint_normSq_le
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) {time : Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq ((grid.occurrences.get source).point time) ≤ grid.framed.bank.ambient.normSqBound :=
  grid.framed.bank.ambient.normSq_le_normSqBound (grid.occurrences.point_boundary source unit).1

/-- Read a uniform angular capacity over the already retained reciprocal charts.

The bank includes the original ambient bound for affine endpoint norms
and the exact nonlinear payments of each component chart at its common
quadrance floor. Original component indices supply the finite fold.
-/
public def prepareAngularCapacity (grid : BoundaryGrid retained neighborhoods higher movementStart) :
    {capacity : Rational // 1 ≤ capacity ∧ grid.framed.bank.ambient.normSqBound ≤ capacity ∧
      ∀ chart : Fin products.components.components.length,
        inversePowerChartCapacity ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
          (retained.seed chart).domain grid.angularQuadranceFloor ≤ capacity} := by
  let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
  let read (chart : Fin products.components.components.length) :=
    inversePowerChartCapacity degree (retained.seed chart).domain grid.angularQuadranceFloor
  let values := List.ofFn read
  let bound := nonnegativeMaximum values
  let first := max (1 : Rational) grid.framed.bank.ambient.normSqBound
  let capacity := max first bound
  refine ⟨capacity, (Basic.le_max_left _ _).trans (Basic.le_max_left _ _),
    (Basic.le_max_right _ _).trans (Basic.le_max_left _ _), fun chart => ?_⟩
  have member : read chart ∈ values := Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨chart, rfl⟩
  exact (le_nonnegativeMaximum_of_mem member).trans (Basic.le_max_right _ _)

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
