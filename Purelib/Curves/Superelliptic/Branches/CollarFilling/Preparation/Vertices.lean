module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.LabelInjectivity
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Vertices
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Topology.Mesh.CornerWalks.Map
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Corner walks in the original retained branch-cap faces -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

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

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The saved annular and ear-bank closure has native corner walks before its labels are lifted. -/
private theorem native_vertex_connection
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (embedded : InnerEmbedded polygon collar) :
    Nonempty (CornerWalks.VertexConnection cap.subdivisionTail.fillingTail.closureTail.closed.val.faces) := by
  let filling := cap.subdivisionTail.fillingTail
  let inner := filling.inner
  let rows := filling.rows
  let cut := filling.cut
  let pair := filling.pair
  let cancelled := filling.cancelled
  let closure := filling.closureTail
  let inward := closure.inward
  let outerEdges := closure.outerEdges
  let innerEdges := closure.innerEdges
  let closed := closure.closed
  have embeddedWord : Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (inner.1.val index)) :=
    Eq.mpr (congrArg (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      Rational.Polygon.Boundary.Embedded (Nat.zero_lt_succ (collar.count - 3 + 2))
        (fun index => collar.inner (word index))) inner.1.property)
      (embedded.word polygon collar)
  exact InnerFilling.refined_vertexConnection_exists
    polygon collar inner.1.val inner.1.property inner.2 cap.interior rows cut.val cut.property
    pair.val pair.property cancelled.val cancelled.property inward.val inward.property
    outerEdges.val innerEdges.val outerEdges.property innerEdges.property closed.val closed.property.1 embeddedWord

/-- Every pair of incident faces of the original mapped cap is connected through the same vertex.

The saved annular rows and successful inner ear filling already give
their native vertex paths. The original injective cap labels and exact
indexed face positions lift the same walks to this cap's retained bank.
-/
theorem vertex_connection
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole) (embedded : InnerEmbedded polygon collar) :
    Nonempty (CornerWalks.VertexConnection cap.indexed.triangulation.faces) := by
  let closure := cap.subdivisionTail.fillingTail.closureTail
  let closed := closure.closed
  obtain ⟨localConnection⟩ := native_vertex_connection cap embedded
  let result := closure.labelledResult
  let positions := Fin.Bijection.cast cap.triangles_length.symm
  have readings (index : Fin (Fin.Family.total collar.count (fun _ => cap.interior + 2) +
      (collar.count - 3 + 1))) :
      cap.indexed.triangulation.faces (positions.forward index) =
        VertexSewing.OrientedTriangle.map cap.labels (closed.val.faces index) := by
    let mapped := positions.forward index
    have readback : Fin.cast result.triangles_length.symm index = mapped :=
      (Fin.Bijection.cast_forward cap.triangles_length.symm index).symm
    have listed := result.2.2.2.property.1 index
    have native := congrArg (VertexSewing.OrientedTriangle.map cap.labels) (closed.property.2 index).symm
    exact (cap.indexed.triangulation_faces mapped).trans
      ((congrArg result.indexed.faces readback).symm.trans (listed.trans native))
  exact ⟨localConnection.map cap.indexed.triangulation.faces cap.labels positions readings
    (cap.labels_injective fineBoundary)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
