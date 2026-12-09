module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word
import Purelib.Data.List.DependentProduct
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial

-- Read the original materialized clock word without executing new Point preparation.
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word

/-! # Point readback for the original materialized signed clock word -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}

open Purelib.Data.List (DependentProduct)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

namespace ClockWord

/-- A bounded Point in the prepared clock word reads its actual scheduled entry. -/
public theorem prepareClockWord_pointAt {endpoints : List Subdivision.Endpoint}
    (index : Fin endpoints.length) :
    pointAt payments (prepareClockWord payments endpoints) index =
      ScheduledPoint.point payments
        (atScheduledClock curve products charts rows retained payments (endpoints.get index)) := by
  let entry (position : Fin endpoints.length) :=
    let owner := atScheduledClock curve products charts rows retained payments (endpoints.get position)
    (⟨owner, ⟨ScheduledPoint.point payments owner, rfl⟩⟩ :
      (owner : ScheduledPoint payments (endpoints.get position)) ×
        {selected : ComponentPoint saved saved.radius.payment source coordinates sheet requested
          (endpoints.get position) //
          selected = ScheduledPoint.point payments owner})
  exact congrArg (fun row => row.2.val) (DependentProduct.get_ofFn endpoints entry index)

set_option cleanup.letToHave false in
/-- The prepared word's bounded Point reads the original scheduled reciprocal program. -/
public theorem prepareClockWord_boundaryParameterAt {endpoints : List Subdivision.Endpoint}
    (index : Fin endpoints.length) :
    (pointAt payments (prepareClockWord payments endpoints) index).boundaryParameter =
      (ScheduledPoint.point payments
        (atScheduledClock curve products charts rows retained payments (endpoints.get index))).boundaryParameter := by
  let read (point : ComponentPoint saved saved.radius.payment source coordinates sheet requested
      (endpoints.get index)) := point.boundaryParameter
  exact congrArg read (prepareClockWord_pointAt payments index)

end ClockWord
end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
