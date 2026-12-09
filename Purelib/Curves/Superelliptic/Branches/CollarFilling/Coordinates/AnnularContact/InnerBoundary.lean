module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Contact
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Cases

/-! # Native signed contact between the annular row and its retained inner filling -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals (innerIndex retainVertex)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner corner_map)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Mapping both retained corners preserves their agreement with the same positive side. -/
private theorem map_corner_side {firstCount lastCount : Nat}
    (map : Fin firstCount → Fin lastCount) (triangle : Stokes.OrientedTriangle firstCount)
    (first last : Fin 3)
    (read : (⟨corner triangle first, corner triangle last⟩ : Stokes.OrientedEdge firstCount) = triangle.edge first) :
    (⟨corner (VertexSewing.OrientedTriangle.map map triangle) first,
      corner (VertexSewing.OrientedTriangle.map map triangle) last⟩ : Stokes.OrientedEdge lastCount) =
      (VertexSewing.OrientedTriangle.map map triangle).edge first := by
  have mapped : (VertexSewing.OrientedTriangle.map map triangle).edge first =
      VertexSewing.OrientedEdge.map map (triangle.edge first) := by
    rcases Fin.Cases.three first with rfl | rfl | rfl <;> rfl
  have corners := congrArg₂ (fun left right => (⟨left, right⟩ : Stokes.OrientedEdge lastCount))
    (corner_map map triangle first) (corner_map map triangle last)
  exact corners.trans ((congrArg (VertexSewing.OrientedEdge.map map) read).trans mapped.symm)

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

set_option cleanup.letToHave false in
/-- The unchanged annular face and the saved filling host give the actual opposite signed sources.

The filling source retains both original ordered corners of the supplied
boundary owner. Its face is the original appended inner face of this cap.
-/
@[expose] public def innerBoundaryContact
    (index : Fin G.polygon.joinedReadings.length)
    (owner : cap.InnerBoundarySource index) : SourceContact cap.indexed.faces :=
  let polygon := G.polygon
  let collar := G.collar
  let row := Fin.cast collar.count_eq.symm index
  let first : SourceEdge cap.triangles.length := ⟨cap.annularIndex row (Fin.last (cap.interior + 1)), 1, 2⟩
  let last : SourceEdge cap.triangles.length := ⟨cap.innerFaceIndex owner.face, owner.2.val.first, owner.2.val.last⟩
  ⟨first, last, by
    let filled := cap.subdivisionTail.fillingTail.inner.2
    let raw := filled.val.1.val.faces owner.face
    let place (vertex : Fin polygon.joinedReadings.length) :=
      retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
    let mapped := VertexSewing.OrientedTriangle.map place raw
    let actual := cap.indexed.faces last.source
    let startCorner := owner.2.val.first
    let endCorner := owner.2.val.last
    let read (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) :=
      ⟨corner face startCorner, corner face endCorner⟩
    have start := (congrArg (fun face => corner face startCorner) owner.face_read).symm.trans owner.2.val.start_eq
    have finish := (congrArg (fun face => corner face endCorner) owner.face_read).symm.trans owner.2.val.finish_eq
    have native : (⟨corner raw startCorner, corner raw endCorner⟩ :
        Stokes.OrientedEdge polygon.joinedReadings.length) = raw.edge startCorner :=
      (congrArg₂ Stokes.OrientedEdge.mk start finish).trans owner.face_edge.symm
    have relocated := map_corner_side place raw startCorner endCorner native
    have included := map_corner_side cap.labels mapped startCorner endCorner relocated
    have faceRead := cap.indexed_inner_face owner.face
    have lastRead : last.project cap.indexed.faces = actual.edge startCorner :=
      (congrArg read faceRead).trans
        (included.trans (congrArg (fun face => face.edge startCorner) faceRead).symm)
    exact lastRead.trans ((cap.inner_boundary_opposite index owner).trans
      (congrArg Stokes.OrientedEdge.reverse (first.project_eq_edge rfl)).symm)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
