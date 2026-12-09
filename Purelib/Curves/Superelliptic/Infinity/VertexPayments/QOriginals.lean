module

import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowFrames
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport.BankFrames
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation

/-!
# Original frames of paid boundary source vertices

The retained source and cyclic target rows supply the original frames
of the same packed transport. The frame readback uses the two actual
endpoint headers and their stored row ownership.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

section SourceQOriginalFrames

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {branch : BranchPayments retained saved.radius} {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {bank : Fibres.ParameterBank saved requested}

namespace ComponentSampling.PaidVertices

/-- The exact original q-bank endpoint agreement of this same retained paid transport. -/
@[expose] public def BankOriginals
    (vertices : ComponentSampling.PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) saved.radius branch initial requested bank.degree.val bank.budget) : Prop :=
  ComponentPoint.ParameterTransport.BankOriginals
    (parameter_eq := parameter_read saved.radius branch vertices)
    bank (degree_read saved.radius branch vertices) (transport saved.radius branch vertices)

end ComponentSampling.PaidVertices

namespace SourceVertexPayments

/-- The actual retained q transport uses the same original source and cyclic-target q-bank frames.

The expression selects the Transport already stored beside the actual
Point word. Its own source/terminal frame fields are transported only to
the displayed scalar source parameters, retaining the complete original
realizations and finite label order at both ends.
-/
@[expose] public def QOriginals
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) : Prop :=
  ComponentSampling.PaidVertices.BankOriginals (bank := bank) node.values

/-- Read the bank originals of a retained transport from the two supplied endpoint headers.

The transport, its endpoint points and the two actual native row headers
are values and witnesses of the same source occurrence. The proof transports
the stored source and terminal realizations to their original bank parameters.
-/
private theorem transport_originals
    {anchor : ComponentPoint saved saved.radius.payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {rightPoint : ComponentPoint saved saved.radius.payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {targets : List Subdivision.Endpoint}
    {points : ComponentPoint.WordEntries (saved := saved) (payment := saved.radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets}
    {allowance : Rational}
    (degreeRead : anchor.roots.degree.val = bank.degree.val)
    (actual : ComponentPoint.ParameterTransport anchor rightPoint bank.degree.val degreeRead bank.budget parameterAt
      parameter_eq targets points allowance)
    (sourceOwned : HEq (ComponentPoint.cacheHeader anchor)
      (Fibres.ParameterBank.sourceHeader curve prepared charts rows retained bank source))
    (targetOwned : HEq (ComponentPoint.cacheHeader rightPoint)
      (Fibres.ParameterBank.targetHeader curve prepared charts rows retained bank source)) :
    ComponentPoint.ParameterTransport.BankOriginals (parameter_eq := parameter_eq) bank degreeRead actual := by
  let first := actual.2.1
  let last := actual.2.2.2.1
  let transported := actual.2.2.2.2.2.2
  let index := Fin.cast saved.sources.positions_length source
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let canonical := fun time => ((saved.occurrences.get source).point time)⁻¹
  let canonicalLower := ComponentPoint.parameter_lower canonical (fun _ => rfl)
  refine ⟨?_, ?_⟩
  · have originalRead := transported.val.source_original.trans first.property
    have retagged := ParameterBudget.FibreAt.atValue_original transported.val.source (canonical 0)
      (parameter_eq 0) (canonicalLower 0 (by constructor <;> decide))
    have ownerRead := ComponentPoint.frameAt_of_row index (bank.original.get index)
      bank.degree bank.budget (Fibres.parameter_lower bank.original index) (bank.get index)
      source coordinates sheet ⟨0, by constructor <;> decide⟩
      (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained bank source)
      anchor degreeRead sourceOwned (parameterAt 0) (parameter_eq 0)
    exact retagged.trans
      ((congrArg (fun original : Frame.Realization (parameterAt 0) bank.degree.val =>
        Eq.mp (congrArg (fun point : Canonical => Frame.Realization point bank.degree.val)
          (parameter_eq 0)) original) originalRead).trans ownerRead)
  · have originalRead := transported.val.terminal_original.trans last.property
    have retagged := ParameterBudget.FibreAt.atValue_original transported.val.terminal (canonical 1)
      (parameter_eq 1) (canonicalLower 1 (by constructor <;> decide))
    have ownerRead := ComponentPoint.frameAt_of_row next (bank.original.get next)
      bank.degree bank.budget (Fibres.parameter_lower bank.original next) (bank.get next)
      source coordinates sheet ⟨1, by constructor <;> decide⟩
      (Fibres.ParameterBank.target_point_eq curve prepared charts rows retained bank source)
      rightPoint ((rightPoint.roots.degree_eq anchor.roots).trans degreeRead)
      targetOwned (parameterAt 1) (parameter_eq 1)
    exact retagged.trans
      ((congrArg (fun original : Frame.Realization (parameterAt 1) bank.degree.val =>
        Eq.mp (congrArg (fun point : Canonical => Frame.Realization point bank.degree.val)
          (parameter_eq 1)) original) originalRead).trans ownerRead)

/-- The retained endpoint headers derive original-frame agreement for every actual physical sheet.

Both whole Point headers come from the original SourceVertexPayments
invariant. The saved payment equality, same original ParameterRows and
actual Transport source/terminal laws close the two scalar frame reads;
no local-index, component-count or matching-agreement premise is supplied.
-/
public theorem qOriginals
    (node : SourceVertexPayments saved branch source coordinates sheet initial requested bank) : QOriginals node := by
  let vertices := node.values
  let actual : ComponentSampling.PaidVertices.Transport saved.radius branch vertices :=
    ComponentSampling.PaidVertices.transport saved.radius branch vertices
  have originals := transport_originals (bank := bank)
    (parameter_eq := ComponentSampling.PaidVertices.parameter_read saved.radius branch vertices)
    (ComponentSampling.PaidVertices.degree_read saved.radius branch vertices) actual
    node.property.1 node.property.2
  exact originals

end SourceVertexPayments

end SourceQOriginalFrames

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
