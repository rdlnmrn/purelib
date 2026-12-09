module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Rat.Fraction
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Fin.Cyclic.Successor

/-! The native signed radial contact between consecutive original collar rows. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals (CyclicOuterRefinement)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The unchanged second face and the successor's last fan read opposite native radial sides. -/
private theorem row_radial_opposite {count interior vertexCount : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior) (index : Fin count)
    (labels : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) → Fin vertexCount) :
    let next := Successor.cyclicSuccessor positive index
    let first := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2)
        ⟨index, Fin.last (interior + 1)⟩))
    let last := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2)
        ⟨next, (Fin.last interior).castSucc⟩))
    (⟨last.second, last.third⟩ : Stokes.OrientedEdge vertexCount) =
      (⟨first.third, first.first⟩ : Stokes.OrientedEdge vertexCount).reverse := by
  intro next first last
  have secondFace : ¬ (Fin.last (interior + 1)).val < interior + 1 := Nat.lt_irrefl _
  have fanFace : (Fin.last interior).castSucc.val < interior + 1 := Nat.lt_succ_self _
  have fanLast : ¬ (Fin.last interior).castSucc.val < interior := Nat.lt_irrefl _
  let read (row : Fin count) (face : Fin (interior + 2)) :=
    (rows.mesh_encoded_face row face).trans (CyclicOuterRefinement.row_face_read (rows.row row) face)
  dsimp only [first, last]
  rw [read index (Fin.last (interior + 1)), read next (Fin.last interior).castSucc,
    dite_eq_right secondFace, dite_eq_left fanFace, dite_eq_right fanLast]
  rfl

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

set_option cleanup.letToHave false in
/-- The second face of one row and the final fan of its actual cyclic successor share a radial contact.

The directed source sides are the outgoing second face's third-to-first
corner pair and the next row's final fan's second-to-third corner pair.
Both faces use the original retained cap occurrence indices.
-/
@[expose] public def rowContact
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) :
    SourceContact cap.indexed.faces :=
  let positive := G.polygon.joinedReadings_pos.trans_eq
    G.collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let before := Fin.last (cap.interior + 1)
  let after := (Fin.last cap.interior).castSucc
  ⟨⟨cap.annularIndex index before, 2, 0⟩, ⟨cap.annularIndex next after, 1, 2⟩, by
    let rows := cap.subdivisionTail.fillingTail.rows
    let firstSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.third, face.first⟩
    let lastSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.second, face.third⟩
    have firstRead := congrArg firstSide (indexed_annular_face cap index before)
    have lastRead := congrArg lastSide (indexed_annular_face cap next after)
    exact lastRead.trans
      ((row_radial_opposite rows index cap.labels).trans (congrArg Stokes.OrientedEdge.reverse firstRead).symm)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
