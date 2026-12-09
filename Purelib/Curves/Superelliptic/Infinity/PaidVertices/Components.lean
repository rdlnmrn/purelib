module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.Sampling.ComponentWords
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-! Component equality of the endpoints of one retained paid word. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Fraction (Rational)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open SourceComponentSampling (BranchPayments)

namespace ComponentSampling

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- The aligned specialization retains its original endpoint component equality.

Its proof uses the original ordered pair law and terminal scalar
readback. It makes no assertion about the q trace's native indices.
-/
private theorem paidVertices_component_eq
    {aligned : AlignedOuterRadius retained movementStart}
    (branch : BranchPayments retained (PSum.inr aligned))
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (PSum.inr aligned) branch initial requested degree budget) :
    vertices.endpoints.val.1.component = vertices.endpoints.val.2.component := by
  rcases vertices with ⟨endpoints, _reciprocal, ⟨_native,
    _qDepth, _floor, sampling, targets, entries⟩, _sourceFibre, _fibres,
    ⟨_transport, ⟨_firstPayment, _payments, pairs⟩, _nativeSteps, _homotopyRows⟩⟩
  exact (endpoints_component_eq ⟨0, by constructor <;> decide⟩ endpoints.val.1 targets.val entries.val
    (targetWordWithin sampling targets) pairs).trans entries.property

/-- The final retained Point has the anchor component supplied by the same word equations.

The proof follows the original dependent product in its existing order.
Stationary and repeated occurrences remain present; only the final scalar
component is read from the original word evidence.
-/
private theorem finalPoint_component_of_word
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (targets : List Subdivision.Endpoint) →
    (entries : PointEntries (payment := payment) (requested := requested) targets) →
    ComponentPoint.WordComponents anchor current entry targets entries →
      (finalPoint current entry targets entries).component = anchor.component
  | _current, _entry, [], _entries, same => same
  | _current, _entry, next :: remaining, entries, same =>
      finalPoint_component_of_word anchor next entries.1 remaining entries.2 same.2

namespace PaidVertices

/-- Both actual endpoints of one retained paid word have the same original component.

The genuine singleton, reciprocal and aligned branch evidence supplies
the same word equations. The original stored terminal-Point readback
then identifies its supplied target, without a native-index assumption.
-/
public theorem component_eq
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    {degree : Nat.Positive.RootDegree}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    vertices.endpoints.val.1.component = vertices.endpoints.val.2.component := by
  rcases vertices with ⟨endpoints, _reciprocal, ⟨_native,
    _qDepth, floor, sampling, targets, entries⟩, _sourceFibre, _fibres,
    ⟨_transport, payments, _steps, _homotopyRows⟩⟩
  have components := vertexWordComponents radius branch floor.val sampling targets endpoints.val entries payments
  have terminal := finalPoint_component_of_word endpoints.val.1
    ⟨0, by constructor <;> decide⟩ endpoints.val.1 targets.val entries.val components
  exact terminal.symm.trans entries.property

end PaidVertices

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
