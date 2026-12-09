module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Triangulation.Edges
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Triangulation.Corner

/-! # Opposite inner boundary source of a retained cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

/-- Read the original filling boundary owner at a retained polygon occurrence.

The boundary host belongs to the same inner filling. Its retained bounded face
and side can be placed in the cap's original ordered triangle bank.
-/
@[expose] def InnerBoundarySource
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin polygon.joinedReadings.length) :=
  InnerFilling.BoundaryPreparation polygon collar cap.subdivisionTail.fillingTail.inner.2 index

namespace InnerBoundarySource

open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Triangulation (Corner)

set_option cleanup.letToHave false in
/-- The retained inner boundary host ends at the next original face corner.

Both corner indices belong to the same saved positive filling face. Its
exact edge readback fixes the endpoint label, and positivity distinguishes
the original three corner positions.
-/
theorem last_eq_cyclicSuccessor
    {cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq}
    {index : Fin polygon.joinedReadings.length} (owner : cap.InnerBoundarySource index) :
    owner.2.val.last = cyclicSuccessor (by decide) owner.2.val.first := by
  let filled := cap.subdivisionTail.fillingTail.inner.2
  let mesh := filled.val.1.val
  have distinct : Corner.DistinctFaces mesh := by
    intro face
    let triangle := mesh.faces face
    have apart (edge : Stokes.OrientedEdge polygon.joinedReadings.length)
        (member : edge ∈ triangle.boundary) : edge.start ≠ edge.finish := fun same =>
      (Geometry.Rational.Triangulation.boundary_edge_coordinates_ne collar.inner triangle
        (filled.val.1.property.2 face) edge member) (congrArg collar.inner same)
    exact ⟨apart ⟨triangle.first, triangle.second⟩ List.mem_cons_self,
      apart ⟨triangle.second, triangle.third⟩ (List.mem_cons_of_mem _ List.mem_cons_self),
      apart ⟨triangle.third, triangle.first⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  let first := owner.2.val.first
  let last := owner.2.val.last
  let next := cyclicSuccessor (by decide) first
  have finish : corner (mesh.faces owner.face) last = index :=
    (congrArg (fun triangle => corner triangle last) owner.face_read).symm.trans owner.2.val.finish_eq
  let nextSource : SourceEdge (collar.count - 3 + 1) := ⟨owner.face, first, next⟩
  have nextFinish : corner (mesh.faces owner.face) next = index :=
    (congrArg Stokes.OrientedEdge.finish (nextSource.project_eq_edge (faces := mesh.faces) rfl)).trans
      (congrArg Stokes.OrientedEdge.finish owner.face_edge)
  exact Corner.vertex_injective distinct owner.face last next (finish.trans nextFinish.symm)

end InnerBoundarySource

end PreparedCapAt

/-- Transport the original boundary-owner operation to the same saved collar.

Each query takes its actual retained word and filling and calls the original
boundary lookup once. Only the collar index changes along its saved identity.
-/
private def boundarySource
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    (index : Fin G.polygon.joinedReadings.length) :
    (data : InnerData G.polygon G.collar) →
      InnerFilling.BoundaryPreparation G.polygon G.collar data.2 index := by
  let polygon := G.polygon
  let directions := G.directions
  let maker (actual : ParameterPath.Polygon.Collar polygon directions) : Type 2 :=
    (data : InnerData polygon actual) → InnerFilling.BoundaryPreparation polygon actual data.2 index
  let original : maker G.result.1.val := fun data =>
    InnerFilling.prepareBoundary G data.1.val data.1.property data.2 index
  exact Eq.mp (congrArg maker G.result_collar) original

/-- Select once the original filling face opposite the retained collar's inward side.

The same balanced geometry supplies the boundary-member proof. The cap
supplies its original filling and signed polygon index, preserving the actual
face, original ordered corners and the complementary clock.
-/
def prepareInnerBoundarySource (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.polygon.joinedReadings.length) :
    cap.InnerBoundarySource index :=
  boundarySource G index cap.subdivisionTail.fillingTail.inner

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
