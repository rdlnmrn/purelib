module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.InteriorQEntry
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
public import Purelib.Data.List.Search
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Exact-clock readings of an original signed source payment -/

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

/-- The original cache owner at an exact scheduled clock.

The outer cases retain the saved source or terminal Point. An existing
interior clock retains its bounded original paid target position. A
genuinely new clock retains the whole Point and q fibre constructed
together by the original interior entry producer.
-/
@[expose] def ScheduledPoint
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (endpoint : Subdivision.Endpoint) : Type _ :=
  let targets := ComponentSampling.PaidVertices.targets saved.radius branch payments.values
  PSum (endpoint.parameter = 0)
    (PSum (endpoint.parameter = 1)
      (PSum {index : Fin targets.length // (targets.get index).parameter = endpoint.parameter}
        (ComponentPoint.QEntry (saved := saved) (payment := saved.radius.payment) (source := source)
          (coordinates := coordinates) (sheet := sheet) (requested := requested) bank.degree.val bank.budget
          (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint)))

namespace ScheduledPoint

/-- Read the actual signed Point of the retained clock owner without preparing a new cache. -/
@[expose] def point
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {endpoint : Subdivision.Endpoint} (cached : ScheduledPoint payments endpoint) :
    ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint :=
  let vertices := payments.values
  let PointAt := ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint
  PSum.casesOn (motive := fun _ => PointAt) cached
    (fun first => vertices.endpoints.val.1.atParameter first.symm)
    (fun afterFirst => PSum.casesOn (motive := fun _ => PointAt) afterFirst
      (fun last => vertices.endpoints.val.2.atParameter last.symm)
      (fun inside => PSum.casesOn (motive := fun _ => PointAt) inside
        (fun selected =>
          let original := ComponentSampling.PaidVertices.targetPoint saved.radius branch vertices selected.val
          original.atParameter selected.property)
        (fun interior => interior.1)))

/-- The selected actual Point keeps its paid source anchor's component at any unit clock.

This includes a newly prepared interior Point. The certificate reads
the original signed target word and its branch's paid movement law.
-/
theorem component_eq_anchor
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {endpoint : Subdivision.Endpoint} (cached : ScheduledPoint payments endpoint) :
    (point payments cached).component = payments.values.endpoints.val.1.component :=
  ComponentSampling.PaidVertices.point_component saved.radius branch payments.values (point payments cached)

end ScheduledPoint

section Preparation

variable (curve prepared charts rows retained)

/-- Reuse a retained signed endpoint at an existing clock and prepare genuinely new rational cuts.

The endpoints zero and one read the original cached source and cyclic
target before searching the already prepared interior target word.
An absent interior clock uses the same original signed source,
coordinates, sheet, anchor and q budget through the existing point
constructor. All retagging uses only equality of endpoint parameters.
-/
@[expose] def atScheduledClock
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (endpoint : Subdivision.Endpoint) : ScheduledPoint payments endpoint := by
  let vertices := payments.values
  let ends := vertices.endpoints
  if first : endpoint.parameter = 0 then
    exact .inl first
  else if last : endpoint.parameter = 1 then
    exact .inr (.inl last)
  else
    let targets := ComponentSampling.PaidVertices.targets saved.radius branch vertices
    let accepts := fun candidate : Subdivision.Endpoint => candidate.parameter = endpoint.parameter
    match List.Search.firstOccurrence accepts (fun candidate => inferInstanceAs (Decidable (accepts candidate)))
        targets with
    | some selected =>
      have same : (targets.get selected.index).parameter = endpoint.parameter :=
        (congrArg Subdivision.Endpoint.parameter selected.entry_eq).symm.trans selected.accepted
      exact .inr (.inr (.inl ⟨selected.index, same⟩))
    | none =>
      let interior := prepareInteriorQEntry curve prepared charts rows retained saved saved.radius rfl
        source coordinates sheet requested bank.degree bank.budget ends.val.1 ends.property endpoint
      exact .inr (.inr (.inr interior))

end Preparation

end SourceVertexPayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
