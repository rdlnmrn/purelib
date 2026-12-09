module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.Topology.Surface.Sewing.VertexSewing

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Surface.Sewing

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {oldDepth newDepth : Nat} {source : Refinement cells oldDepth} {fine : Refinement cells newDepth}
  {exteriors : Exteriors source}

/-- Transport the original incoming sheet to the selected signed fine child.

The transport follows the original fine move bank along precisely the
descendants preceding that child. Its inverse recovers the original
incoming sheet from an actual fine lift.
-/
public def childSheetTransport (fine : Refinement cells newDepth) (occurrence : exteriors.Occurrence)
    {extra : Nat} (child : Fin (2 ^ extra)) : Fin.Bijection degree.value degree.value :=
  Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries)
    ((PreparedBoxBoundary.descendants extra occurrence.key).take child.val)

namespace Subdivision

variable {fineExteriors : Exteriors fine}
  {occurrence : exteriors.Occurrence} {extra : Nat} {sheet : Fin degree.value}
  {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}

/-- The lifted child list has one original position per dyadic descendant. -/
public theorem edges_length (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    prepared.edges.length = 2 ^ extra :=
  (prepared.2.val.entries_length.trans prepared.2.val.1.entries_length).trans
    ((congrArg List.length prepared.keys_eq).trans (PreparedBoxBoundary.descendants_length extra occurrence.key))

/-- Each retained child reads the forward sheet transport on its exact signed prefix. -/
public theorem incoming_child_eq (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (child : Fin (2 ^ extra)) :
    prepared.incoming (Fin.cast prepared.edges_length.symm child) =
      (occurrence.childSheetTransport fine child).forward sheet := by
  let index := Fin.cast prepared.edges_length.symm child
  have wordRead := congrArg (fun keys => keys.take child.val) prepared.keys_eq
  exact (prepared.incoming_eq index).trans (congrArg
    (fun keys => (Fin.Bijection.along
      (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries) keys).forward sheet)
    wordRead)

/-- Read a bounded child as the actual signed occurrence of the original fine exterior.

Its exterior position and selected move are read from the retained
location word. The child keeps the original face and reversal flag.
-/
public def childOccurrence (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) : fineExteriors.Occurrence := by
  let word := prepared.2.val
  let exterior := fineExteriors.get occurrence.face
  have entriesRead : word.1.entries = word.1.1.map exterior.entryAt := word.1.2.property.1
  have entriesLength : word.1.entries.length = word.1.1.length :=
    (congrArg List.length entriesRead).trans (Map.length_map exterior.entryAt word.1.1)
  have entryBound : index.val < word.1.entries.length := index.isLt.trans_eq word.entries_length
  have positionBound : index.val < word.1.1.length := entryBound.trans_eq entriesLength
  let position := word.1.1[index.val]'positionBound
  have mappedBound : index.val < (word.1.1.map exterior.entryAt).length :=
    positionBound.trans_eq (Map.length_map exterior.entryAt word.1.1).symm
  have selectedRead : prepared.selected index = exterior.entryAt position :=
    (getElem_congr entriesRead (Eq.refl index.val) entryBound).trans
      (Map.getElem_map exterior.entryAt word.1.1 index.val positionBound mappedBound)
  exact ⟨occurrence.face, position, prepared.selected index, selectedRead⟩

/-- The same bounded child occurrence reads the displayed key in its original direction. -/
public theorem childOccurrence_key (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    (prepared.childOccurrence index).key =
      prepared.keys[index.val]'(index.isLt.trans_eq
        (prepared.2.val.entries_length.trans prepared.2.val.1.entries_length)) := by
  unfold childOccurrence
  exact prepared.2.val.getElem_key index

/-- The bounded child occurrence stays on the original coarse occurrence's face. -/
public theorem childOccurrence_face (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    (prepared.childOccurrence index).face = occurrence.face := by
  unfold childOccurrence
  rfl

/-- The bounded child occurrence carries the lifted subdivision edge on the original face. -/
public theorem childOccurrence_indexedEdge (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    Eq.ndrec (motive := fun f => Purelib.Topology.Polygon.Stokes.OrientedEdge (fine.mesh f).vertices.count)
      ((prepared.childOccurrence index).entry.1.indexedEdge (prepared.childOccurrence index).entry.2
        (prepared.incoming index)) (prepared.childOccurrence_face index) =
      prepared.edges.get index := by
  unfold childOccurrence
  exact (congrArg ((prepared.selected index).1.indexedEdge (prepared.selected index).2)
    (prepared.incoming_eq index)).trans (prepared.2.val.getElem index).symm

/-- Read the original signed samples under their actual selected fine occurrence.

The original fine coordinate bank and samples keep the same requested
clock, incoming sheet, and orientation. The exact input and value names
are transported without repeating an inverse lookup or any sample call.
-/
public def childOccurrenceSamples (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (coordinates : EdgeBank.Entry.Coordinates (fine.mesh occurrence.face) (prepared.selected index).1)
    (readings : EdgeBank.Entry.SignedSamples
      ((cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
        |>.withDepthFloor newDepth)
      (fine.mesh occurrence.face) (fine.moves occurrence.face) (prepared.selected index).1
      (prepared.selected_member index) coordinates (prepared.selected index).2 (prepared.incoming index) time inside) :
    let child := prepared.childOccurrence index
    let signedInside := EdgeBank.Entry.orientedTime_inside (prepared.selected index).2 inside
    (actualCoordinates : Occurrence.Coordinates child) ×
      {actual : Occurrence.Samples child actualCoordinates (prepared.incoming index) time inside //
        actual.input = EdgeBank.Entry.Samples.input (inside := signedInside) readings ∧
        actual.value = EdgeBank.Entry.Samples.value (inside := signedInside) readings} := by
  unfold childOccurrence
  exact ⟨coordinates, readings, rfl, rfl⟩

/-- The signed child at its retained incoming sheet maps to the same actual lifted fine edge.

The original coordinate prefix supplies the incoming label, and the
supplied fine identification maps the already lifted edge.
-/
public theorem childOccurrence_edge {sewing : fineExteriors.Sewing} {vertices : VertexBank fine}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (identified : sewing.Vertices vertices) (index : Fin prepared.edges.length) :
    identified.occurrenceEdge (prepared.childOccurrence index) (prepared.incoming index) =
      VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face) (prepared.edges[index.val]'index.isLt) := by
  unfold childOccurrence
  change VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face)
    ((prepared.selected index).1.indexedEdge (prepared.selected index).2 (prepared.incoming index)) = _
  have label := congrArg ((prepared.selected index).1.indexedEdge (prepared.selected index).2)
    (prepared.incoming_eq index)
  exact congrArg (VertexSewing.OrientedEdge.map (identified.cellMap occurrence.face))
    (label.trans (prepared.2.val.getElem index).symm)

end Subdivision

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
