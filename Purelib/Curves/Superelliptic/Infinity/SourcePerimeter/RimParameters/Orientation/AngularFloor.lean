module

import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks
public import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # A common positive angular coefficient for the original signed sources -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.Data.Rat.List.Minimum
  (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The positive coefficient of the angular margin on an original signed source.

This is one quarter of the determinant of the two exact directed source
endpoints at zero. The affine clock span supplies the remaining factor.
-/
@[expose] public def angularCoefficient
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) : Rational :=
  let edge := (grid.occurrences.get source).key
  Affine.Triangle.determinant 0 edge.1 edge.2 / 4

/-- The original directed source gives a positive angular coefficient. -/
public theorem angularCoefficient_pos
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) :
    0 < grid.angularCoefficient source :=
  div_pos_direct (grid.sourceKey_origin_determinant_pos source) (by decide)

/-- Fold a common positive angular coefficient over the original signed source order.

Each entry is taken from the retained occurrence at its actual native
index. Every interval on that entry uses the same lower coefficient.
-/
public def prepareAngularFloor (grid : BoundaryGrid retained neighborhoods higher movementStart) :
    {floor : Rational // 0 < floor ∧
      ∀ source : Fin grid.sources.positions.length, floor ≤ grid.angularCoefficient source} := by
  let values := List.ofFn grid.angularCoefficient
  have positive (value : Rational) (listed : value ∈ values) : 0 < value := by
    obtain ⟨source, read⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp listed
    exact (grid.angularCoefficient_pos source).trans_eq read
  exact ⟨positiveMinimum values, positiveMinimum_pos values positive, fun source =>
    positiveMinimum_le_of_mem (Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨source, rfl⟩)⟩

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
