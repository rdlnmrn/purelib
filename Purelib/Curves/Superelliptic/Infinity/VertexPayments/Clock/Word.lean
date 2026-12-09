module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Fibres
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
public import Purelib.Data.List.DependentProduct

/-! # Shared signed point caches at the original consecutive affine clocks -/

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

/-- The actual selected Point and its original scheduled clock owner at every bounded endpoint occurrence. -/
@[expose] public def ClockWord (endpoints : List Subdivision.Endpoint) : Type _ :=
  DependentProduct endpoints fun index =>
    let endpoint := endpoints.get index
    (owner : ScheduledPoint payments endpoint) ×
      {selected : ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint //
        selected = ScheduledPoint.point payments owner}

/-- Prepare every given clock once in the supplied original endpoint order.

The same clock owner supplies its complete selected Point. Existing
clock occurrences reuse the original saved Point, and new clocks retain
their complete q-entry and the exact original signed coordinate program.
-/
@[expose] public def prepareClockWord (endpoints : List Subdivision.Endpoint) : ClockWord payments endpoints :=
  DependentProduct.ofFn endpoints fun index =>
    let owner := atScheduledClock curve products charts rows retained payments (endpoints.get index)
    ⟨owner, ⟨ScheduledPoint.point payments owner, rfl⟩⟩

namespace ClockWord

/-- Read the same actual Point cached in one bounded occurrence of the original clock list. -/
@[expose] public def pointAt {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) :
    ComponentPoint saved saved.radius.payment source coordinates sheet requested (endpoints.get index) :=
  (DependentProduct.get endpoints word index).2.val

/-- The actual paired q fibre at this retained word occurrence, with its cached Point readback. -/
@[expose] public def QEntryAt {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) : Type _ :=
  {entry : ScheduledPoint.QEntryAtClock payments (endpoints.get index) // entry.1 = pointAt payments word index}

/-- Read the original paired fibre of the same retained signed Point. -/
public def qEntryAt {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) : QEntryAt payments word index :=
  let owned := DependentProduct.get endpoints word index
  ⟨ScheduledPoint.qEntry payments owned.1,
    (ScheduledPoint.qEntry_point payments owned.1).trans owned.2.property.symm⟩

/-- Materialize every scheduled fibre once in the original retained endpoint order.

The original paired q entry is read at its exact clock. Both adjacent
child edges can consume that same cached pair and its frame readback.
-/
public def prepareQEntries {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints) :
    DependentProduct endpoints (QEntryAt payments word) :=
  DependentProduct.ofFn endpoints (qEntryAt payments word)

/-- Every actual stored clock Point belongs to the original signed source anchor's component. -/
public theorem pointAt_component {endpoints : List Subdivision.Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) :
    (pointAt payments word index).component = payments.values.endpoints.val.1.component := by
  let owned := DependentProduct.get endpoints word index
  have identity : (pointAt payments word index) = ScheduledPoint.point payments owned.1 :=
    owned.2.property
  exact (congrArg ComponentPoint.component identity).trans
    (ScheduledPoint.component_eq_anchor payments owned.1)

/-- Adjacent consecutive edges reuse both images of the same original signed clock occurrence.

The predecessor's finish and successor's start are the identical bounded
position in the supplied endpoint word. Both observed affine names are
read from the same selected Point and its original ordinary sheet.
-/
public theorem adjacentImages (left : Subdivision.Endpoint) (targets : List Subdivision.Endpoint)
    (word : ClockWord payments (left :: targets)) (previous next : Fin targets.length)
    (adjacent : previous.val + 1 = next.val) :
    (pointAt payments word previous.succ).image = (pointAt payments word next.castSucc).image :=
  congrArg (fun index : Fin (left :: targets).length => (pointAt payments word index).image)
    (Fin.ext adjacent)

end ClockWord

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
