module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeCuts
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport.Fibres
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair.Parameter
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points

-- The Point correspondence reduces the original private ScheduledPoint.point reader.
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock

/-! # Original signed q fibres at scheduled clocks -/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace SourceVertexPayments

variable {branch : BranchPayments retained saved.radius} {bank : Fibres.ParameterBank saved requested}

namespace ScheduledPoint

open ComponentSampling.PaidVertices (parameterAt parameter_read transport targetPoint targetPoint_get)

/-- The existing q-entry type at the saved signed source's own reciprocal program. -/
@[expose] def QEntryAtClock
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (endpoint : Subdivision.Endpoint) : Type _ :=
  let vertices := payments.values
  ComponentPoint.QEntry (saved := saved) (payment := saved.radius.payment) (source := source)
    (coordinates := coordinates) (sheet := sheet) (requested := requested)
    bank.degree.val bank.budget (parameterAt saved.radius branch vertices)
    (parameter_read saved.radius branch vertices) endpoint

set_option cleanup.letToHave false in
/-- Read the actual q fibre and its original Point at the scheduled clock.

Native clocks read the original fine transport, retaining the bounded
target ordinal. An inserted clock uses its already paired q entry on
the original saved reciprocal program.
-/
def qEntry
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {endpoint : Subdivision.Endpoint} (cached : ScheduledPoint payments endpoint) :
    QEntryAtClock payments endpoint :=
  let vertices := payments.values
  let actual := transport saved.radius branch vertices
  let EntryAt := QEntryAtClock payments endpoint
  PSum.casesOn (motive := fun _ => EntryAt) cached
    (fun first => actual.firstQEntry.atParameter first.symm)
    (fun afterFirst => PSum.casesOn (motive := fun _ => EntryAt) afterFirst
      (fun last => actual.lastQEntry.atParameter last.symm)
      (fun interior => PSum.casesOn (motive := fun _ => EntryAt) interior
        (fun selected => (actual.targetQEntry selected.val).atParameter selected.property)
        (fun inserted => inserted.onProgram (parameterAt saved.radius branch vertices)
          (parameter_read saved.radius branch vertices))))

set_option cleanup.letToHave false in
/-- The q-entry reader keeps the same whole original scheduled Point and its two named image channels. -/
theorem qEntry_point
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {endpoint : Subdivision.Endpoint} (cached : ScheduledPoint payments endpoint) :
    (qEntry payments cached).1 = point payments cached := by
  let vertices := payments.values
  let actual := transport saved.radius branch vertices
  cases cached with
  | inl first =>
    exact (actual.firstQEntry.atParameter_point first.symm).trans
      (congrArg (fun entry => entry.atParameter first.symm) actual.firstQEntry_point)
  | inr afterFirst =>
    cases afterFirst with
    | inl last =>
      exact (actual.lastQEntry.atParameter_point last.symm).trans
        (congrArg (fun entry => entry.atParameter last.symm) actual.lastQEntry_point)
    | inr interior =>
      cases interior with
      | inl selected =>
        let original := actual.targetQEntry selected.val
        have same : original.1 = targetPoint saved.radius branch vertices selected.val :=
          (actual.targetQEntry_point selected.val).trans
            (targetPoint_get saved.radius branch vertices selected.val).symm
        exact (original.atParameter_point selected.property).trans
          (congrArg (fun entry => entry.atParameter selected.property) same)
      | inr inserted =>
        exact inserted.onProgram_point (parameterAt saved.radius branch vertices)
          (parameter_read saved.radius branch vertices)

end ScheduledPoint
end SourceVertexPayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
