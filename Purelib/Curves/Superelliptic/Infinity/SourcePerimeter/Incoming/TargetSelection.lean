module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.EndpointPositions
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Sheets
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Inverses
import Purelib.RootIsolation.Power.Mesh.Transport

/-! # Inverse reading of an actual signed target table -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments

open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Read the original local incoming sheet whose signed target has the supplied infinity position.

The actual target table selects the physical outgoing sheet. The saved
signed matching then returns its original local incoming sheet.
-/
@[expose] public def targetTableSheet (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (source : Fin saved.sources.positions.length) (position : Position prepared.components.decomposition) :
    Fin sheets := by
  let index := Fin.cast saved.sources.positions_length source
  let next := cyclicSuccessor saved.sources.keys_positive index
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := Fin.ext rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  let occurrence := (saved.occurrences.get source).entry
  exact (Mesh.EdgeBank.signedMatching occurrence.1 occurrence.2).backward
    (Fibre.tableSheet (payments.bank.original.get next) source tables.lastTable position)

/-- The original signed target table recovers the inverse-selected position exactly. -/
public theorem targetTablePosition_tableSheet (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (source : Fin saved.sources.positions.length) (position : Position prepared.components.decomposition) :
    targetTablePosition payments endpoints source (targetTableSheet payments endpoints source position) = position := by
  let index := Fin.cast saved.sources.positions_length source
  let next := cyclicSuccessor saved.sources.keys_positive index
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := Fin.ext rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  let occurrence := (saved.occurrences.get source).entry
  let matching := Mesh.EdgeBank.signedMatching occurrence.1 occurrence.2
  let table := tables.lastTable
  let outgoing := Fibre.tableSheet (payments.bank.original.get next) source table position
  change Fibre.tablePosition (payments.bank.original.get next) source table
    (matching.forward (matching.backward outgoing)) = position
  exact (congrArg (Fibre.tablePosition (payments.bank.original.get next) source table)
    (matching.forward_backward outgoing)).trans
      (Fibre.tablePosition_tableSheet (payments.bank.original.get next) source table position)

/-- Reading an original signed target position and its inverse preserves the same local incoming sheet. -/
public theorem targetTableSheet_tablePosition (payments : SourcePayments saved initial requested)
    (endpoints : BoundaryGrid.Endpoints saved payments.bank.original)
    (source : Fin saved.sources.positions.length) (localSheet : Fin sheets) :
    targetTableSheet payments endpoints source (targetTablePosition payments endpoints source localSheet) =
      localSheet := by
  let index := Fin.cast saved.sources.positions_length source
  let next := cyclicSuccessor saved.sources.keys_positive index
  have sourceRead : Fin.cast saved.sources.positions_length.symm index = source := Fin.ext rfl
  let tables : EndpointTables.AtSource payments.bank.original index source :=
    Eq.mp (congrArg (EndpointTables.AtSource payments.bank.original index) sourceRead)
      (BoundaryGrid.Endpoints.get endpoints index)
  let occurrence := (saved.occurrences.get source).entry
  let matching := Mesh.EdgeBank.signedMatching occurrence.1 occurrence.2
  let table := tables.lastTable
  let raw := payments.bank.original.get next
  change matching.backward
    (Fibre.tableSheet raw source table (Fibre.tablePosition raw source table (matching.forward localSheet))) =
      localSheet
  exact (congrArg matching.backward (Fibre.tableSheet_tablePosition raw source table
    (matching.forward localSheet))).trans (matching.backward_forward localSheet)

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
