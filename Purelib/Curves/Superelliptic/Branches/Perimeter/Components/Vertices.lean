module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Vertices
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original source label uniqueness across the retained infinity rims -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Equal native labels and source columns select the same original word position in one retained row. -/
private theorem position_val_eq {Label : Type} {count width : Nat}
    (rounds : Fin count → List Label) (length : Fin count → Nat)
    (position : (row : Fin count) → Fin (rounds row).length → Fin width → Fin (length row))
    (unique : ∀ row, (rounds row).Nodup) {first last : Fin count} (owner : first = last)
    (firstRound : Fin (rounds first).length) (lastRound : Fin (rounds last).length)
    {firstSource lastSource : Fin width} (column : firstSource = lastSource)
    (label : (rounds first).get firstRound = (rounds last).get lastRound) :
    (position first firstRound firstSource).val = (position last lastRound lastSource).val := by
  cases owner
  have round : firstRound = lastRound :=
    Fin.ext (Nodup.getElem_index_injective (unique first) firstRound.isLt lastRound.isLt label)
  exact congrArg Fin.val (congrArg₂ (position first) round column)

/-- A retained rim start identifies its original return component and bounded position.

The geometric frame start identifies the original signed fine source.
On that source the retained label distinguishes the incoming sheet. The
same stored prefix bijection recovers the starting sheet and the saved
first-return decomposition identifies its unique component and round.
-/
public theorem componentWordAt_start_owner (perimeter : attached.Perimeter)
    {first last : Fin perimeter.decomposition.components.length}
    {before : Fin (perimeter.componentWordAt first).length} {after : Fin (perimeter.componentWordAt last).length}
    (same : ((perimeter.componentWordAt first).get before).start =
      ((perimeter.componentWordAt last).get after).start) :
    first = last ∧ before.val = after.val := by
  let decomposition := perimeter.decomposition
  let packets := decomposition.components
  let firstPacket := packets.get first
  let lastPacket := packets.get last
  let left := perimeter.componentSourceAt firstPacket before
  let right := perimeter.componentSourceAt lastPacket after
  let incoming := perimeter.incoming.values
  let source := attached.2.2
  let identify := fineRealized.identified
  let leftLabel := firstPacket.2.get left.val.1
  let rightLabel := lastPacket.2.get right.val.1
  let leftEdge := identify.occurrenceEdge (source.get left.val.2) ((incoming left.val.2).forward leftLabel)
  let rightEdge := identify.occurrenceEdge (source.get right.val.2) ((incoming right.val.2).forward rightLabel)
  let embed : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have leftRead : ((perimeter.componentWordAt first).get before).start = embed leftEdge.start :=
    congrArg OrientedEdge.start (((congrArg (perimeter.componentWord firstPacket).get left.property).symm).trans
      (perimeter.componentWord_get_source firstPacket left.val.1 left.val.2))
  have rightRead : ((perimeter.componentWordAt last).get after).start = embed rightEdge.start :=
    congrArg OrientedEdge.start (((congrArg (perimeter.componentWord lastPacket).get right.property).symm).trans
      (perimeter.componentWord_get_source lastPacket right.val.1 right.val.2))
  have mapped : embed leftEdge.start = embed rightEdge.start := leftRead.symm.trans (same.trans rightRead)
  have labels : leftEdge.start = rightEdge.start :=
    Fin.ext (congrArg (fun vertex : Fin (fineRealized.vertices.count + caps.counts.total) => vertex.val) mapped)
  have sourceRead := source.start_injective labels
  have sameSource := sourceRead.1
  have sameSheet := sourceRead.2
  have seedRead : leftLabel = rightLabel :=
    (incoming left.val.2).forward_injective (sameSheet.trans
      ((congrArg (fun position => (incoming position).forward rightLabel) sameSource).symm))
  let read := fun component : perimeter.Component => component.2.labels
  have allUnique : (packets.flatMap read).Nodup :=
    Eq.mp (congrArg List.Nodup decomposition.labels_eq) decomposition.labels_nodup
  have rightMember : leftLabel ∈ lastPacket.2.labels :=
    Eq.mpr (congrArg (· ∈ lastPacket.2.labels) seedRead) (lastPacket.2.get_mem right.val.1)
  have owner : first = last := Flatten.index_eq_of_common_member packets read allUnique first last
    leftLabel (firstPacket.2.get_mem left.val.1) rightMember
  have positionRead := position_val_eq
    (fun row => (packets.get row).2.labels) (fun row => (perimeter.componentWordAt row).length)
    (fun row => perimeter.componentSourcePosition (packets.get row))
    (fun row => (packets.get row).2.labels_nodup) owner left.val.1 right.val.1 sameSource seedRead
  exact ⟨owner, (congrArg Fin.val left.property).symm.trans
    (positionRead.trans (congrArg Fin.val right.property))⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
