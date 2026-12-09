module

public import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Ordered sums over the original joined packet rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

/-- The paired joined word has one full native chord block for each original packet row. -/
private theorem joined_block_size (polygon : Polygon path) :
    polygon.joinedReadings.length = cycle.edges.length * path.chords.length :=
  polygon.joinedReadings_length.trans
    (congrArg (fun length => cycle.edges.length * length) path.length.symm)

set_option cleanup.letToHave false in
/-- A joined chord's bounded block coordinate reads its original packet row. -/
private theorem row_at_block (polygon : Polygon path) (packet : Fin cycle.edges.length)
    (chord : Fin path.chords.length) :
    row polygon (Fin.cast (joined_block_size polygon).symm (Data.Fin.block packet chord)) = packet := by
  let packets := List.ofFn fun index : Fin cycle.edges.length => index
  let fiber (packet : Fin cycle.edges.length) : List (Segment path) :=
    List.ofFn fun position : Fin path.chords.length => (packet, some position)
  let joined := packets.flatMap fiber
  have width (packet : Fin cycle.edges.length) (_ : packet ∈ packets) :
      (fiber packet).length = path.chords.length := List.OfFn.Basic.length_ofFn
  have packetBound : packet.val < packets.length := packet.isLt.trans_eq
    (List.OfFn.Basic.length_ofFn (function := fun index : Fin cycle.edges.length => index)).symm
  let index := Fin.cast (joined_block_size polygon).symm (Data.Fin.block packet chord)
  have bounded : index.val < joined.length :=
    List.Flatten.flatMap_index_lt packets fiber path.chords.length width ⟨packet.val, packetBound⟩ chord
  have packetRead : packets[packet.val]'packetBound = packet := List.OfFn.Basic.getElem_ofFn _ packet packetBound
  have memberBound : chord.val < (fiber (packets[packet.val]'packetBound)).length :=
    chord.isLt.trans_eq (width _ (List.getElem_mem packetBound)).symm
  have localRead : (fiber (packets[packet.val]'packetBound))[chord.val]'memberBound =
      (packets[packet.val]'packetBound, some chord) :=
    List.OfFn.Basic.getElem_ofFn _ chord memberBound
  have joinedRead : joined[index.val]'bounded = (packet, some chord) :=
    (List.Flatten.getElem_flatMap_uniform packets fiber path.chords.length width
      packet.val packetBound chord.val chord.isLt bounded).trans
      (localRead.trans (congrArg (fun packet => (packet, some chord)) packetRead))
  have labels : joined = polygon.joinedReadings.map Prod.fst :=
    polygon.joined_segments_chords.symm.trans polygon.joinedSegments_eq
  have labelBound : index.val < (polygon.joinedReadings.map Prod.fst).length :=
    bounded.trans_eq (congrArg List.length labels)
  have mapped : joined[index.val]'bounded = (polygon.joinedReadings[index.val]'index.isLt).1 :=
    (getElem_congr labels rfl bounded).trans
      (List.Map.getElem_map Prod.fst polygon.joinedReadings index.val index.isLt labelBound)
  exact (row_eq polygon index).trans (congrArg Prod.fst (mapped.symm.trans joinedRead))

/-- Sum packet weights across the actual joined chord word in original block order.

Each original packet occurs with the same complete bounded chord word.
The sum uses the saved paired readings and their original row labels.
-/
public theorem sumFin_row {Value : Type u} [CommRing Value] (polygon : Polygon path)
    (weight : Fin cycle.edges.length → Value) :
    sumFin (fun index : Fin polygon.joinedReadings.length => weight (row polygon index)) =
      sumFin (fun packet : Fin cycle.edges.length => sumFin (fun _ : Fin path.chords.length => weight packet)) := by
  let original (index : Fin polygon.joinedReadings.length) := weight (row polygon index)
  let block (index : Fin (cycle.edges.length * path.chords.length)) :=
    original (Fin.cast (joined_block_size polygon).symm index)
  have reads (packet : Fin cycle.edges.length) (chord : Fin path.chords.length) :
      block (Data.Fin.block packet chord) = weight packet :=
    congrArg weight (row_at_block polygon packet chord)
  exact (sumFin_cast (joined_block_size polygon).symm original).symm.trans
    ((sumFin_blocks block).trans (sumFin_congr (fun packet => sumFin_congr (reads packet))))

end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
