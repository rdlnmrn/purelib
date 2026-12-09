module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables
public import Purelib.RootIsolation.Power.Mesh.Transport

/-!
# Point maps of sewn boundary endpoints

The common point of two consecutive signed occurrences identifies their
realized vertex points on the same retained row.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace EndpointTables

/-- Realized point-map equality at the common endpoint of two sewn occurrences.

The equality of native rows transports the second occurrence's original
tables. The signed edge endpoints then supply the two vertex-map readbacks.
-/
public theorem pointMap_join
    (original : BoundaryGrid.Fibres saved requested) (first last : Fin saved.sources.positions.length)
    (sameIndex : Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive
      (Fin.cast saved.sources.positions_length first) = Fin.cast saved.sources.positions_length last)
    (firstTables : AtSource original (Fin.cast saved.sources.positions_length first) first)
    (lastTables : AtSource original (Fin.cast saved.sources.positions_length last) last)
    (firstSheet lastSheet : Fin sheets)
    (sewn : (saved.realized.identified.occurrenceEdge (saved.occurrences.get first) firstSheet).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get last) lastSheet).start) :
    let index := Fin.cast saved.sources.positions_length first
    let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
    let firstOccurrence := saved.occurrences.get first
    let lastOccurrence := saved.occurrences.get last
    let target := (Mesh.EdgeBank.signedMatching firstOccurrence.entry.1 firstOccurrence.entry.2).forward firstSheet
    let lastAt : AtSource original next last :=
      Eq.mpr (congrArg (fun position => AtSource original position last) sameIndex) lastTables
    saved.realized.identified.pointMap firstOccurrence.face (original.get next).1.val
        firstTables.lastMember target =
      saved.realized.identified.pointMap lastOccurrence.face (original.get next).1.val
        lastAt.firstMember lastSheet := by
  let index := Fin.cast saved.sources.positions_length first
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let lastIndex := Fin.cast saved.sources.positions_length last
  let firstOccurrence := saved.occurrences.get first
  let lastOccurrence := saved.occurrences.get last
  let target := (Mesh.EdgeBank.signedMatching firstOccurrence.entry.1 firstOccurrence.entry.2).forward firstSheet
  let lastAt : AtSource original next last :=
    Eq.mpr (congrArg (fun position => AtSource original position last) sameIndex) lastTables
  have sourceCast (source : Fin saved.sources.positions.length) :
      Fin.cast saved.sources.positions_length.symm (Fin.cast saved.sources.positions_length source) = source := by
    apply Fin.ext
    rfl
  have firstPoint : (original.get next).1.val = firstOccurrence.key.2 :=
    (original.finish_point index).trans
      (congrArg (fun source => (saved.occurrences.get source).key.2) (sourceCast first))
  have lastPoint : (original.get next).1.val = lastOccurrence.key.1 :=
    (congrArg (fun position : Fin saved.sources.keys.length => (original.get position).1.val) sameIndex).trans
      ((original.start_point lastIndex).trans
        (congrArg (fun source => (saved.occurrences.get source).key.1) (sourceCast last)))
  have firstMap : saved.realized.identified.pointMap firstOccurrence.face
      (original.get next).1.val firstTables.lastMember target =
        (saved.realized.identified.occurrenceEdge firstOccurrence firstSheet).finish :=
    (saved.realized.identified.pointMap_congr rfl firstPoint firstTables.lastMember
      (firstOccurrence.entry.1.signedLastMember firstOccurrence.entry.2) target).trans
        (congrArg (saved.realized.identified.cellMap firstOccurrence.face)
          (firstOccurrence.entry.1.indexedEdge_endpoints firstOccurrence.entry.2 firstSheet).2.symm)
  have lastMap : saved.realized.identified.pointMap lastOccurrence.face
      (original.get next).1.val lastAt.firstMember lastSheet =
        (saved.realized.identified.occurrenceEdge lastOccurrence lastSheet).start :=
    (saved.realized.identified.pointMap_congr rfl lastPoint lastAt.firstMember
      (lastOccurrence.entry.1.signedFirstMember lastOccurrence.entry.2) lastSheet).trans
        (congrArg (saved.realized.identified.cellMap lastOccurrence.face)
          (lastOccurrence.entry.1.indexedEdge_endpoints lastOccurrence.entry.2 lastSheet).1.symm)
  exact firstMap.trans (sewn.trans lastMap.symm)

/-- Retained source tables read the same physical position after transporting their row.

Only the equality of original row indices is used. The table and the
physical sheet are carried through the transport.
-/
public theorem sourcePosition_reindex
    (original : BoundaryGrid.Fibres saved requested) (source : Fin saved.sources.positions.length)
    (sheet : Fin sheets) {left right : Fin saved.sources.keys.length} (same : left = right)
    (tables : AtSource original right source) :
    Fibre.tablePosition (original.get left) source
      (Eq.mpr (congrArg (fun position => AtSource original position source) same) tables).firstTable sheet =
      Fibre.tablePosition (original.get right) source tables.firstTable sheet := by
  cases same
  rfl

end EndpointTables

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
