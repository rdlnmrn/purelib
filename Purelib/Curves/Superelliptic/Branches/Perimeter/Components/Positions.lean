module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Signed source positions in original fine outer component words -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- Read the same natural index through exact equality of its two bounded words. -/
private theorem get_same {Entry : Type} {left right : List Entry} (same : left = right)
    (index : Nat) (bounded : index < left.length) (other : index < right.length) :
    left[index]'bounded = right[index]'other := by
  cases same
  rfl

set_option cleanup.letToHave false in
/-- Decode a bounded component position to its actual retained round and fine signed source.

The finite quotient and remainder read the original row-major layout.
The returned pair retains the equality with the original word position.
-/
def componentSourceAt (perimeter : attached.Perimeter) (component : perimeter.Component)
    (index : Fin (perimeter.componentWord component).length) :
    {source : Fin component.2.labels.length × Fin attached.2.1.positions.length //
      perimeter.componentSourcePosition component source.1 source.2 = index} := by
  let width := attached.2.1.positions.length
  let rounds := component.2.labels.length
  have size : (perimeter.componentWord component).length = width * rounds :=
    (perimeter.componentWord_length component).trans (Nat.mul_comm rounds width)
  have positive : 0 < width := Nat.lt_of_lt_of_eq attached.2.1.keys_positive attached.2.1.positions_length.symm
  let code := Fin.cast size index
  let round := Code.first positive code
  let source := Code.second positive code
  have read := congrArg Fin.val (Code.encode_decode positive code)
  have commute : round.val * width + source.val = width * round.val + source.val :=
    congrArg (· + source.val) (Nat.mul_comm round.val width)
  exact ⟨⟨round, source⟩, Fin.eq_of_val_eq
    ((perimeter.componentSourcePosition_val component round source).trans (commute.trans read))⟩

/-- This word lookup reads the original signed occurrence at the actual cached incoming sheet.

The retained return orbit supplies its round's starting sheet and the
same incoming table advances it to the specified fine source. The result
identifies the bounded position in the original component word itself.
-/
theorem componentWord_get_source (perimeter : attached.Perimeter) (component : perimeter.Component)
    (round : Fin component.2.labels.length) (source : Fin attached.2.1.positions.length) :
    (perimeter.componentWord component).get (perimeter.componentSourcePosition component round source) =
      VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total) (fineRealized.identified.occurrenceEdge
        (attached.2.2.get source) ((perimeter.incoming.values source).forward (component.2.get round))) := by
  let words := perimeter.sheetWords
  let before := component.2.labels.flatMap words.get
  let width := attached.2.1.positions.length
  let includeEdge := VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total (n := fineRealized.vertices.count))
  let index := perimeter.componentSourcePosition component round source
  let atBefore := round.val * width + source.val
  have bounded := Flatten.flatMap_index_lt component.2.labels words.get width
    (fun sheet _ => words.length sheet) round source
  have afterBound := bounded.trans_eq (Map.length_map includeEdge before).symm
  have same := perimeter.componentWord_eq component
  have positionRead : index.val = atBefore := perimeter.componentSourcePosition_val component round source
  have atWord : atBefore < (perimeter.componentWord component).length := positionRead ▸ index.isLt
  have indexRead : index = ⟨atBefore, atWord⟩ := Fin.ext positionRead
  have mapped : (perimeter.componentWord component).get index =
      (before.map includeEdge).get ⟨atBefore, afterBound⟩ :=
    (congrArg (perimeter.componentWord component).get indexRead).trans (get_same same atBefore atWord afterBound)
  have read := Map.getElem_map includeEdge before atBefore bounded afterBound
  have block := Flatten.getElem_flatMap_uniform component.2.labels words.get width
    (fun sheet _ => words.length sheet) round.val round.isLt source.val source.isLt bounded
  have actual := words.get_source (component.2.get round) source
    (source.isLt.trans_eq (words.length (component.2.get round)).symm)
  exact mapped.trans (read.trans (congrArg includeEdge (block.trans actual)))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
