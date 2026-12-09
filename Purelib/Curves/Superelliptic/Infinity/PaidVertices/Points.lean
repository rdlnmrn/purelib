module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Curves.Superelliptic.Infinity.Sampling.ComponentWords
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ComponentAgreement
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments.Clock
public import Purelib.Data.List.DependentProduct
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- The bounded target reads the original anchor component from the supplied word equations. -/
private theorem target_component_of_word
    {widths : Option (List Rational)} {payment : OuterRadius retained widths}
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (payment := payment) (requested := requested) targets) →
    ComponentPoint.WordComponents anchor current entry targets entries →
    (index : Fin targets.length) →
      (List.DependentProduct.get targets entries index).component = anchor.component
  | _current, _entry, [], _entries, _components, index => Fin.elim0 index
  | _current, _entry, next :: remaining, entries, components, index =>
    Fin.cases
      (ComponentPoint.wordComponents_first anchor next entries.1 remaining entries.2 components.2)
      (fun child => target_component_of_word anchor next entries.1 remaining entries.2 components.2 child)
      index

namespace PaidVertices

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- Read one original paid Point at its retained bounded target position.

This reads the same dependent point product used by the q transport.
The original matching, component label and signed sample programs stay
attached to that target and its physical source sheet.
-/
public def targetPoint (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (index : Fin (targets radius branch vertices).length) :
    ComponentPoint saved radius.payment source coordinates sheet requested
      ((targets radius branch vertices).get index) := by
  rcases vertices with ⟨_endpoints, _reciprocal, ⟨_native,
    _qDepth, _floor, _sampling, word, entries⟩, _sourceFibre, _fibres, ⟨_transport, _payments, _steps, _rows⟩⟩
  exact List.DependentProduct.get word.val entries.val index

/-- Read the original dependent target Point spine retained by the signed vertex word.

This reads the same complete word supplied to parameter and native transport.
The index family uses the original paid word without recasting its clocks.
-/
@[expose] public def targetEntries
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ComponentPoint.WordEntries (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) (targets radius branch vertices) :=
  vertices.entries.val

/-- A target Point is the indexed field of the same complete retained spine. -/
public theorem targetPoint_get
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (index : Fin (targets radius branch vertices).length) :
    targetPoint radius branch vertices index =
      List.DependentProduct.get (targets radius branch vertices) (targetEntries radius branch vertices) index := by
  rcases vertices with ⟨_endpoints, _reciprocal, ⟨_native,
    _qDepth, _floor, _sampling, word, entries⟩, _sourceFibre, _fibres, ⟨_transport, _payments, _steps, _rows⟩⟩
  rfl

/-- The actual paid target Point lies in the same original component as its source Point. -/
public theorem targetPoint_component
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    (index : Fin (targets radius branch vertices).length) :
    (targetPoint radius branch vertices index).component = vertices.endpoints.val.1.component := by
  rcases vertices with ⟨endpoints, _reciprocal, ⟨_native,
    _qDepth, floor, sampling, word, entries⟩, _sourceFibre, _fibres, ⟨_transport, payments, _steps, _rows⟩⟩
  have components := vertexWordComponents radius branch floor.val sampling word endpoints.val entries payments
  unfold targetPoint
  exact target_component_of_word endpoints.val.1 _ endpoints.val.1 word.val entries.val components index

/-- The actual Point at any clock of the same signed source keeps the paid anchor's component.

The original radius branch chooses the existing component certificate.
Each separating branch uses its same retained signed target word and
its paid component comparisons. Only the supplied Point's own
normalization is needed; no Point or original target is prepared again.
-/
public theorem point_component
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget)
    {endpoint : Subdivision.Endpoint}
    (point : ComponentPoint saved radius.payment source coordinates sheet requested endpoint) :
    point.component = vertices.endpoints.val.1.component := by
  rcases vertices with ⟨endpoints, _reciprocal, ⟨_native,
    _qDepth, floor, sampling, word, entries⟩, _sourceFibre, _fibres, ⟨_transport, payments, _steps, _rows⟩⟩
  have components := vertexWordComponents radius branch floor.val sampling word endpoints.val entries payments
  let targetComponent := target_component_of_word endpoints.val.1 _ endpoints.val.1 word.val entries.val components
  cases radius with
  | inl seed =>
    cases branch with
    | inl singleton =>
      exact prepared.components.component_eq_of_ramification_one singleton.down
        point.component endpoints.val.1.component
    | inr reciprocal =>
      exact clock_component sampling reciprocal.2.2 endpoints.val.1 word.val word.property entries.val
        payments.1 payments.2.1 targetComponent
        (fun first last span => ComponentPoint.component_eq_original_of_span curve prepared charts saved
          reciprocal.1 reciprocal.2.1.val reciprocal.2.1.property reciprocal.2.2 seed.val.2
          sampling first last span) point
  | inr aligned =>
    exact clock_component sampling aligned.movement endpoints.val.1 word.val word.property entries.val
      payments.1 payments.2.1 targetComponent
      (fun first last span => ComponentPoint.component_eq_of_span curve prepared charts saved aligned.powers
        (additional := aligned.additional) aligned.movement aligned.radius sampling first last span) point

end PaidVertices
end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
