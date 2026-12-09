module

public import Purelib.Curves.Superelliptic.Branches.Attachment.RightCap.Cofaces
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.RightCofaces
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.RightCorners
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The actual ordinary or cap coface row on a vertical column cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open LiftedMeshes.VertexPreparation.Collars.Caps (RightCapCofaces prepareRightCapCofaces)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {cell : ClearGrid.Cell curve.polynomial domains.val.bank.ambient}

/-- The original right coface row selected by the actual punctured-face location.

Ordinary locations retain the original side lift and triangle hosts.
Removed locations retain the exact ascending cap row and both native
orders. Either choice uses the supplied starting grid sheet.
-/
@[expose] public def NativeRightCofaces (caps : Caps saved fine fineRealized)
    (location : prepared.faces.Location cell) (sheet : Fin sheets) : Type 1 :=
  match location with
  | .regular face _ => Side.RightCofaces fine.2.val fineRealized.sewn.1 face sheet
  | .hole hole _ => RightCapCofaces fineRealized caps (Fin.cast caps.counts.count_eq.symm hole) sheet

namespace NativeRightCofaces

variable {caps : Caps saved fine fineRealized} {sheet : Fin sheets}

/-- Read the oriented coface edge word in the actual combined ordinary and cap vertex bank. -/
@[expose] public def edges (caps : Caps saved fine fineRealized) (location : prepared.faces.Location cell) :
    NativeRightCofaces caps location sheet → List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
  match location with
  | .regular face _ => fun row => row.1.edges.map (VertexSewing.OrientedEdge.map
      (fun vertex => Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face vertex)))
  | .hole _ _ => fun row => row.2.1.val

/-- The actual native coface word compares to the original right corners at its paid start and finish sheets. -/
public theorem endpoints (location : prepared.faces.Location cell) (row : NativeRightCofaces caps location sheet)
    (member : cell ∈ domains.val.bank.grid.cells) :
    let first := Side.rightCorner (refined := fine.2.val) saved.1 location false
    let last := Side.rightCorner (refined := fine.2.val) saved.1 location true
    let arrived := (prepared.edges.sideMatching cell member .right).forward sheet
    let read := fun corner : fine.2.val.Corner => fun label =>
      Fin.castAdd caps.counts.total (fineRealized.identified.cellMap corner.face (corner.index label))
    PathEndpoints OrientedEdge.start OrientedEdge.finish (edges caps location row)
      (read first sheet) (read last arrived) := by
  cases location with
  | regular face same =>
      let original := prepared.faces.regularAt face
      let target := Side.finishCorner fine.2.val face .right
      let vertex := fun vertex => Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face vertex)
      have action := prepared.edges.sideMatching_congr same original.member member .right
      have moved := congrArg (fun matching => vertex (target.index (matching.forward sheet))) action
      exact (SewingProjection.pathEndpoints_map vertex (Side.RightCofaces.endpoints row)).castFinish moved
  | hole position same =>
      let family := Fin.cast caps.counts.count_eq.symm position
      let original := prepared.faces.holes[position.val]'position.isLt
      let selected := Fin.cast caps.counts.count_eq family
      have sameIndex : selected = position := Fin.ext rfl
      let vertex := fun index (upper : Bool) label =>
        let face := ((saved.1.get index).get .right).val
        let corner : fine.2.val.Corner := ⟨face, false, upper⟩
        Fin.castAdd caps.counts.total (fineRealized.identified.cellMap face (corner.index label))
      let action := fun index : Fin prepared.faces.holes.length =>
        let hole := prepared.faces.holes[index.val]'index.isLt
        (prepared.edges.sideMatching hole.cell hole.member .right).forward sheet
      have movedStart := congrArg (fun index => vertex index false sheet) sameIndex
      have cornerFinish := congrArg (fun index => vertex index true (action index)) sameIndex
      have returned := congrArg (fun matching => vertex position true (matching.forward sheet))
        (prepared.edges.sideMatching_congr same original.member member .right)
      exact ((RightCapCofaces.endpoints row).castStart movedStart).castFinish (cornerFinish.trans returned)

end NativeRightCofaces

/-- The same bounded source location and original native cofaces, with their mapped word retained once. -/
@[expose] public def NativeRightRow (caps : Caps saved fine fineRealized)
    (member : cell ∈ domains.val.bank.grid.cells) (sheet : Fin sheets) : Type 1 :=
  (location : {value : prepared.faces.Location cell // value = prepared.faces.locate cell member}) ×
  (row : NativeRightCofaces caps location.val sheet) ×
  {word : List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) //
    word = NativeRightCofaces.edges caps location.val row}

namespace NativeRightRow

variable {caps : Caps saved fine fineRealized} {member : cell ∈ domains.val.bank.grid.cells} {sheet : Fin sheets}

/-- Read the retained row's mapped lower or upper corner at the supplied original grid sheet. -/
@[expose] public def vertex (row : NativeRightRow caps member sheet) (upper : Bool) (label : Fin sheets) :
    Fin (fineRealized.vertices.count + caps.counts.total) :=
  let corner := Side.rightCorner (refined := fine.2.val) saved.1 row.1.val upper
  Fin.castAdd caps.counts.total (fineRealized.identified.cellMap corner.face (corner.index label))

/-- The original mapped word connects the retained row corners at exactly the incoming and arrived sheets. -/
public theorem endpoints (row : NativeRightRow caps member sheet) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish row.2.2.val (row.vertex false sheet)
      (row.vertex true ((prepared.edges.sideMatching cell member .right).forward sheet)) :=
  row.2.2.property.symm ▸ NativeRightCofaces.endpoints row.1.val row.2.1 member

/-- The retained location selects the same vertex as the original located column cell. -/
public theorem vertex_of_location (row : NativeRightRow caps member sheet) (upper : Bool) (label : Fin sheets) :
    row.vertex upper label =
      let corner := Side.rightCorner (refined := fine.2.val) saved.1 (prepared.faces.locate cell member) upper
      Fin.castAdd caps.counts.total (fineRealized.identified.cellMap corner.face (corner.index label)) :=
  congrArg (fun location =>
    let corner := Side.rightCorner (refined := fine.2.val) saved.1 location upper
    Fin.castAdd caps.counts.total (fineRealized.identified.cellMap corner.face (corner.index label))) row.1.property

end NativeRightRow

/-- Locate one actual original column cell and materialize its true native coface row at the paid sheet. -/
public def prepareNativeRightRow (fineRealized : prepared.VertexPreparation
    ⟨prepared.cells.depth + fine.1, fine.2.val⟩) (caps : Caps saved fine fineRealized)
    (member : cell ∈ domains.val.bank.grid.cells) (sheet : Fin sheets) : NativeRightRow caps member sheet := by
  let location := prepared.faces.locate cell member
  let row : NativeRightCofaces caps location sheet :=
    match location with
    | .regular face _ => Side.prepareRightCofaces fine.2.val fineRealized.sewn.1 face sheet
    | .hole hole _ => prepareRightCapCofaces fineRealized caps (Fin.cast caps.counts.count_eq.symm hole) sheet
  exact ⟨⟨location, rfl⟩, row, NativeRightCofaces.edges caps location row, rfl⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
