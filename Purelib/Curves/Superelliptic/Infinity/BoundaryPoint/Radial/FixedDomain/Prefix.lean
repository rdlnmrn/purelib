module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.FixedDomain.Box
public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Geometry.Rational.Box.Neighborhood.Segment

/-! # A positive prefix of the original signed affine boundary occurrence in its fixed domain -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line_zero)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat}

set_option cleanup.letToHave false in
/-- Select a positive prefix of the same original signed occurrence in its already fixed higher-power domain.

The left clock is the retained first endpoint. Its exact affine point and
the original directed key determine the selected right clock. All clocks
of the prefix keep strict membership in the same affine inverse box.
-/
public def prepareFixedHigherPrefix
    (entry : ComponentPoint saved payment source coordinates sheet requested .first)
    {higherPower : 2 ≤ curve.infinityBasePower} (fixed : entry.FixedHigherDomain higherPower) :
    {edge : Subdivision.ParameterEdge // edge.left = .first ∧ 0 < edge.right.parameter ∧
      ∀ time, 0 ≤ time → time ≤ edge.right.parameter →
        fixed.affineBox.StrictContains ((saved.occurrences.get source).point time)} := by
  let occurrence := saved.occurrences.get source
  let box := fixed.affineBox
  let first := occurrence.key.1
  let direction := occurrence.key.2 - first
  have firstRead : entry.point.val = first :=
    entry.point.property.1.trans ((occurrence.point_eq 0).trans (line_zero first direction))
  have strict : box.StrictContains first := (congrArg box.StrictContains firstRead).mp fixed.affinePoint_inside
  let chosen := Box.Neighborhood.selectLinePrefix box first direction strict
  let right : Subdivision.Endpoint := ⟨chosen.val, chosen.property.1.le, chosen.property.2.1⟩
  exact ⟨⟨.first, right⟩, rfl, chosen.property.1, fun time nonnegative ordered =>
    (congrArg box.StrictContains (occurrence.point_eq time)).mpr (chosen.property.2.2 time nonnegative ordered)⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
