module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.SidePositions
import Purelib.Data.Fin.Cyclic.Successor

/-! # Locate the directed source of an original annular face -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement (SidePosition)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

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
/-- Include the original annular side in the cap face bank at its positive corner order. -/
@[expose] public def annularSideSource
    (positive : 0 < G.collar.count)
    (position : SidePosition G.collar.count cap.interior) :
    SourceEdge cap.triangles.length :=
  let coordinates := position.coordinates positive
  ⟨cap.annularIndex coordinates.1 coordinates.2.1, coordinates.2.2,
    cyclicSuccessor (by decide) coordinates.2.2⟩

set_option cleanup.letToHave false in
/-- Decode one positive annular source to its original boundary or contact position.

The returned original annular row and side recover the complete
supplied source, including its retained face and both ordered corners.
-/
public def locateAnnularSide
    (positive : 0 < G.collar.count)
    (source : SourceEdge cap.triangles.length)
    (row : Fin G.collar.count) (child : Fin (cap.interior + 2))
    (decoded : cap.decodeFace source.source = Sum.inl ⟨row, child⟩)
    (ordered : source.last = cyclicSuccessor (by decide) source.first) :
    {position : SidePosition G.collar.count cap.interior //
      annularSideSource G cap positive position = source} := by
  let found := SidePosition.locate positive row child source.first
  let read (coordinates : Fin G.collar.count × Fin (cap.interior + 2) × Fin 3) :
      SourceEdge cap.triangles.length :=
    ⟨cap.annularIndex coordinates.1 coordinates.2.1, coordinates.2.2,
      cyclicSuccessor (by decide) coordinates.2.2⟩
  have face := cap.annularIndex_of_decode source.source row child decoded
  have exactSource := congrArg₂ (fun face last => (⟨face, source.first, last⟩ : SourceEdge cap.triangles.length))
    face.symm ordered.symm
  exact ⟨found.val, (congrArg read found.property).trans exactSource⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
