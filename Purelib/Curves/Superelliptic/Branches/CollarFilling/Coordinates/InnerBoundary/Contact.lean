module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Source
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Cases
import Purelib.Data.Fin.Cyclic.Successor

/-! # The original oriented annular and filling sides of a cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

/-- A positive cyclic successor transports along the identity of its size. -/
private theorem succ_cast {first last : Nat} (same : first = last)
    (firstPositive : 0 < first) (lastPositive : 0 < last) (index : Fin first) :
    Fin.cast same (Successor.cyclicSuccessor firstPositive index) =
      Successor.cyclicSuccessor lastPositive (Fin.cast same index) := by
  cases same
  rfl

/-- Vertex relabelling preserves the selected positive side. -/
private theorem mapped_edge {source target : Nat} (labels : Fin source → Fin target)
    (face : Stokes.OrientedTriangle source) (side : Fin 3) :
    (VertexSewing.OrientedTriangle.map labels face).edge side =
      VertexSewing.OrientedEdge.map labels (face.edge side) := by
  rcases Fin.Cases.three side with rfl | rfl | rfl <;> rfl

/-- The unchanged second triangle supplies the forward inner edge of its retained annular row. -/
private theorem annular_inner_edge
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin polygon.joinedReadings.length) :
    let row := Fin.cast collar.count_eq.symm index
    let next := Fin.cast collar.count_eq.symm (Successor.cyclicSuccessor polygon.joinedReadings_pos index)
    (cap.indexed.faces (cap.annularIndex row (Fin.last (cap.interior + 1)))).edge 1 =
      ⟨cap.labels (retainVertex cap.interior (innerIndex row)),
        cap.labels (retainVertex cap.interior (innerIndex next))⟩ := by
  let rows := cap.subdivisionTail.fillingTail.rows
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let row := Fin.cast collar.count_eq.symm index
  let next := Successor.cyclicSuccessor positive row
  let second := Fin.last (cap.interior + 1)
  let labels := cap.labels
  let evaluate (face : Stokes.OrientedTriangle (refinedVertexCount collar.count cap.interior)) :=
    (VertexSewing.OrientedTriangle.map labels face).edge (1 : Fin 3)
  have rowRead := (rows.mesh_encoded_face row second).trans
    (CyclicOuterRefinement.row_face_read (rows.row row) second)
  have lastRead := rowRead.trans (dite_eq_right (Nat.lt_irrefl (cap.interior + 1)))
  have mapped := congrArg (fun face => face.edge (1 : Fin 3)) (cap.indexed_annular_face row second)
  have castNext := succ_cast collar.count_eq.symm polygon.joinedReadings_pos positive index
  exact mapped.trans ((congrArg evaluate lastRead).trans
    (congrArg (fun endpoint => (⟨labels (retainVertex cap.interior (innerIndex row)),
      labels (retainVertex cap.interior (innerIndex endpoint))⟩ : Stokes.OrientedEdge _)) castNext.symm))

/-- The actual selected filling side and annular side are oppositely oriented in the same mapped cap.

The bounded filling host comes from the original boundary lookup.
Its two corners follow the original inner labels in reverse, while the
unchanged second annular triangle uses their original forward order.
-/
theorem inner_boundary_opposite
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin polygon.joinedReadings.length) (owner : cap.InnerBoundarySource index) :
    (cap.indexed.faces (cap.innerFaceIndex owner.face)).edge owner.2.val.first =
      ((cap.indexed.faces (cap.annularIndex (Fin.cast collar.count_eq.symm index)
        (Fin.last (cap.interior + 1)))).edge 1).reverse := by
  let filled := cap.subdivisionTail.fillingTail.inner.2
  let place (vertex : Fin polygon.joinedReadings.length) :=
    retainVertex cap.interior (innerIndex (Fin.cast collar.count_eq.symm vertex))
  let stored := filled.val.1.val.faces owner.face
  let side := owner.2.val.first
  let half := VertexSewing.OrientedTriangle.map place stored
  let original := (congrArg (fun triangle => triangle.edge side) (cap.indexed_inner_face owner.face)).trans
    ((mapped_edge cap.labels half side).trans
      (congrArg (VertexSewing.OrientedEdge.map cap.labels) (mapped_edge place stored side)))
  have backward := congrArg (fun edge => VertexSewing.OrientedEdge.map cap.labels
    (VertexSewing.OrientedEdge.map place edge)) owner.face_edge
  have forward := congrArg Stokes.OrientedEdge.reverse (cap.annular_inner_edge index)
  exact original.trans (backward.trans forward.symm)

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
