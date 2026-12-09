module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Preparation
import Purelib.Curves.Superelliptic.Infinity.Boundary
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Data.Vector.Dependent.Split

-- The endpoint transport and its HEq readback reduce the original parameter-bank producer.
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank

/-!
# Preparation of the original signed perimeter payments

The shared branch, q bank and physical caches are prepared once. The
per-source callback retains its coordinate bank and passes the saved
values to each original sheet payment.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The original complete source payments with their native chord spines by signed source and sheet.

The companion is indexed by the stored coordinate row and actual sheet
word of the supplied source payments, so it preserves those exact words,
source-side clocks and all original endpoint header certificates.
-/
@[expose] public def SourcePayments.WithChords
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat) : Type _ :=
  (payments : SourcePayments saved initial requested) ×
  DependentVector (fun source : Fin saved.sources.positions.length =>
    let row := payments.sources.get source
    DependentVector (fun sheet : Fin sheets =>
      ComponentSampling.PaidVertices.NativeChords saved.radius payments.branch (row.2.get sheet).values))

section SourcePaymentProducer

variable (curve prepared charts rows retained)

set_option cleanup.letToHave false in
/-- Materialize all original signed-source and local-sheet payments from one shared global preparation.

The supplied original native matching vector and endpoint tables are reused.
Component payments and the q parameter bank are constructed before source
callbacks. Each callback prepares its original occurrence coordinates once
and passes that saved value and both global caches to the per-sheet producer.
The original stages, signed rows, q/H budgets and paid stopping rules remain.
-/
public def prepareSourcePaymentsWithChords
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) (endpoints : BoundaryGrid.Endpoints saved original) :
    SourcePayments.WithChords saved initial requested := by
  let branch := SourceComponentSampling.prepareBranchPayments curve prepared charts rows retained saved.radius
  let bank := Fibres.prepareParameterBank saved requested original
  let retainedEndpoints : BoundaryGrid.Endpoints saved bank.original :=
    Eq.mp (congrArg (BoundaryGrid.Endpoints saved) (Fibres.prepareParameterBank_original saved requested original).symm)
      endpoints
  let width := 2 ^ saved.meshes.refined.depth
  let regulars := FrameSources.prepareSides saved.sources
  let words := FrameSources.prepareWords saved.sources width rfl regulars
  let actions := FrameSources.prepareActions saved.sources regulars
  let coarse := FrameSources.Actions.preparePrefixes actions
  let native := FrameSources.prepareNative words
  let incoming := FrameSources.prepareIncoming words coarse native
  let sheetWords := FrameSources.prepareSheetWords saved.occurrences incoming.values
  let SourceRow (source : Fin saved.sources.positions.length) :=
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) ×
      DependentVector (fun sheet : Fin sheets =>
        SourceVertexPayments saved branch source coordinates sheet initial requested bank)
  let ChordRow (source : Fin saved.sources.positions.length) (row : SourceRow source) :=
    DependentVector (fun sheet : Fin sheets =>
      ComponentSampling.PaidVertices.NativeChords saved.radius branch (row.2.get sheet).values)
  let paired : DependentVector (fun source => (row : SourceRow source) × ChordRow source row) :=
    DependentVector.ofFn (size := saved.sources.positions.length) fun source =>
      let occurrence := saved.occurrences.get source
      let chordSampling := SourceOccurrences.prepareReciprocalChordSampling saved.occurrences source
        (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound rfl rfl initial
      let homotopy := SourceOccurrences.ReciprocalChordSampling.prepareHomotopyPayment
        chordSampling rfl bank.degree.val
      let coordinates := Occurrence.Coordinates.ofOccurrence saved.meshes.cells saved.meshes.refined occurrence
      let SheetPayment (sheet : Fin sheets) := SourceVertexPayments saved branch source coordinates sheet
        initial requested bank
      let SheetChords (sheet : Fin sheets) (payment : SheetPayment sheet) :=
        ComponentSampling.PaidVertices.NativeChords saved.radius branch payment.values
      let outcomes : DependentVector (fun sheet => (payment : SheetPayment sheet) × SheetChords sheet payment) :=
        DependentVector.ofFn fun sheet =>
          prepareSourceVertexPaymentsWithChords curve prepared charts rows retained saved branch
            source coordinates sheet initial requested bank chordSampling homotopy
      let ordered := DependentVector.unzip (First := SheetPayment) (Second := SheetChords) outcomes
      ⟨⟨coordinates, ordered.1⟩, ordered.2⟩
  let collected := DependentVector.unzip (First := SourceRow) (Second := ChordRow) paired
  let payments : SourcePayments saved initial requested :=
    ⟨branch, bank, collected.1, retainedEndpoints,
      ⟨regulars, words, actions, coarse, native, incoming, sheetWords⟩⟩
  exact ⟨payments, collected.2⟩

/-- Prepare the same original signed perimeter payments and original endpoint bank. -/
public def prepareSourcePayments
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) (endpoints : BoundaryGrid.Endpoints saved original) :
    SourcePayments saved initial requested :=
  (prepareSourcePaymentsWithChords curve prepared charts rows retained saved initial requested original endpoints).1

/-- The source payments retain the parameter bank prepared from the supplied fibres. -/
private theorem prepareSourcePayments_bank
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) (endpoints : BoundaryGrid.Endpoints saved original) :
    (prepareSourcePayments curve prepared charts rows retained saved initial requested original endpoints).bank =
      Fibres.prepareParameterBank saved requested original := rfl

/-- The source payments retain the same original fibre vector supplied to their bank. -/
public theorem prepareSourcePayments_original
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) (endpoints : BoundaryGrid.Endpoints saved original) :
    (prepareSourcePayments curve prepared charts rows retained saved initial requested
      original endpoints).bank.original =
      original :=
  (congrArg (fun bank : Fibres.ParameterBank saved requested => bank.original)
    (prepareSourcePayments_bank curve prepared charts rows retained saved initial requested original endpoints)).trans
      (Fibres.prepareParameterBank_original saved requested original)

/-- The source payments retain the supplied endpoint tables on the same original fibre vector. -/
public theorem prepareSourcePayments_endpoints
    (saved : BoundaryGrid retained neighborhoods higher movementStart) (initial requested : Nat)
    (original : BoundaryGrid.Fibres saved requested) (endpoints : BoundaryGrid.Endpoints saved original) :
    HEq (prepareSourcePayments curve prepared charts rows retained saved initial requested original endpoints).endpoints
      endpoints := by
  unfold prepareSourcePayments prepareSourcePaymentsWithChords
  exact cast_heq (congrArg (BoundaryGrid.Endpoints saved)
    (Fibres.prepareParameterBank_original saved requested original).symm) endpoints

end SourcePaymentProducer

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
