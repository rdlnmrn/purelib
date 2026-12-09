module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointHeaders
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.InteriorQEntry
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.SourceWordPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget

/-!
# Source vertex payments with the original signed endpoint headers

The bank supplies the two endpoint entries and the shared degree and
budget. One interior producer supplies the paid word, and the original
endpoint laws give its source and target header equalities.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

/-- The original signed vertex payment with the same native endpoint comparison spine.

The two endpoint headers still refer to the original signed bank, and the
comparison data are indexed by its exact retained paid point word.
-/
@[expose] public def SourceVertexPayments.WithChords
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (branch : BranchPayments retained saved.radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat) (bank : Fibres.ParameterBank saved requested) : Type _ :=
  (payment : SourceVertexPayments saved branch source coordinates sheet initial requested bank) ×
    ComponentSampling.PaidVertices.NativeChords saved.radius branch payment.values

section SourceVertexProducer

variable (curve prepared charts rows retained)

set_option cleanup.letToHave false in
/-- Dispatch the same saved radius using already retained source-independent component payments.

The actual endpoint bank and positive-degree budget are read once. Each
source keeps its original signed endpoint and interior point producers;
reciprocal power one follows the same q/native construction and pays its
component evidence from the original m-frame. The supplied branch value
is produced once before signed-source and sheet callbacks.
-/
public def prepareSourceVertexPaymentsWithChords
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (branch : BranchPayments retained saved.radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat) (bank : Fibres.ParameterBank saved requested)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling bank.degree.val) :
    SourceVertexPayments.WithChords saved branch source coordinates sheet initial requested bank := by
  let radius := saved.radius
  let degree := bank.degree
  let budget := bank.budget
  let firstSaved := Fibres.ParameterBank.prepareSourcePoint curve prepared charts rows retained
    bank source coordinates sheet
  let lastSaved := Fibres.ParameterBank.prepareTargetPoint curve prepared charts rows retained
    bank source coordinates sheet
  let firstPair := ComponentPoint.QEntry.forRadius radius rfl firstSaved
  let lastPair := ComponentPoint.QEntry.forRadius radius rfl lastSaved
  let anchor := firstPair.1
  have degree_eq : anchor.roots.degree.val = degree.val := firstPair.degree_eq
  let interior := prepareInteriorQEntry curve prepared charts rows retained saved radius rfl
    source coordinates sheet requested degree budget anchor degree_eq
  let word := prepareSourceWordPaymentsWithChords.{0} curve prepared charts rows retained
    saved radius branch source coordinates sheet initial requested degree.val budget chordSampling homotopy
    firstPair lastPair interior
  let vertices := word.1
  have endpointsRead := prepareSourceWordPaymentsWithChords_endpoints.{0} curve prepared charts rows retained
    saved radius branch source coordinates sheet initial requested degree.val budget chordSampling homotopy
    firstPair lastPair interior
  have firstRead := congrArg (fun endpoints : ComponentSampling.Endpoints (saved := saved)
    (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) radius =>
      ComponentPoint.cacheHeader endpoints.1) endpointsRead
  have lastRead := congrArg (fun endpoints : ComponentSampling.Endpoints (saved := saved)
    (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) radius =>
      ComponentPoint.cacheHeader endpoints.2) endpointsRead
  have firstRadius := ComponentPoint.QEntry.forRadius_cacheHeader radius rfl firstSaved
  have lastRadius := ComponentPoint.QEntry.forRadius_cacheHeader radius rfl lastSaved
  have firstRow := Fibres.ParameterBank.prepareSourcePoint_cacheHeader curve prepared charts rows retained
    bank source coordinates sheet
  have lastRow := Fibres.ParameterBank.prepareTargetPoint_cacheHeader curve prepared charts rows retained
    bank source coordinates sheet
  have firstOwned : HEq (ComponentPoint.cacheHeader vertices.endpoints.val.1)
      (Fibres.ParameterBank.sourceHeader curve prepared charts rows retained bank source) :=
    HEq.trans (heq_of_eq firstRead) (HEq.trans firstRadius (heq_of_eq firstRow))
  have lastOwned : HEq (ComponentPoint.cacheHeader vertices.endpoints.val.2)
      (Fibres.ParameterBank.targetHeader curve prepared charts rows retained bank source) :=
    HEq.trans (heq_of_eq lastRead) (HEq.trans lastRadius (heq_of_eq lastRow))
  exact ⟨⟨vertices, firstOwned, lastOwned⟩, word.2⟩

/-- Prepare the original signed vertex payment from its original shared native endpoint bank. -/
public def prepareSourceVertexPayments
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (branch : BranchPayments retained saved.radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat) (bank : Fibres.ParameterBank saved requested)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling bank.degree.val) :
    SourceVertexPayments saved branch source coordinates sheet initial requested bank :=
  (prepareSourceVertexPaymentsWithChords curve prepared charts rows retained
    saved branch source coordinates sheet initial requested bank chordSampling homotopy).1

end SourceVertexProducer

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
