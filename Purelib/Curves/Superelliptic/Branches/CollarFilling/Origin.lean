module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.SourceFaces
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary.Origin
public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Location
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Queries
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Family
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement

/-! # Native face positions of the original cap's ramification point -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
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

/-- The mapped cap occurrence retains the ordered inner triangle under the original labels.

The append readback selects the right-hand face in the original closure.
Its saved inward mesh and refinement maps retain all three original corners.
-/
theorem indexed_inner_face
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin (collar.count - 3 + 1)) :
    cap.indexed.faces (cap.innerFaceIndex face) = VertexSewing.OrientedTriangle.map cap.labels
      (VertexSewing.OrientedTriangle.map
        (fun vertex => retainVertex cap.interior
          (innerIndex (Fin.cast collar.count_eq.symm vertex)))
        (cap.subdivisionTail.fillingTail.inner.2.val.1.val.faces face)) := by
  let filled := cap.subdivisionTail.fillingTail
  let closed := filled.closureTail
  let count := Fin.Family.total collar.count (fun _ => cap.interior + 2)
  let appended := Stokes.Triangulation.append count (collar.count - 3 + 1) filled.rows.mesh closed.inward.val
  have position : Fin.cast cap.triangles_length (cap.innerFaceIndex face) = Fin.natAdd count face :=
    (congrArg (Fin.cast cap.triangles_length) (cap.innerFaceIndex_eq face)).trans (Fin.ext rfl)
  have native := (congrArg
      (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count cap.interior)
        (collar.count - 3 + 1) => mesh.faces face) closed.inward.property).trans
      (InnerFilling.inRefinement_faces polygon collar filled.inner.2 cap.interior face)
  have original := (cap.sourceFace_append (cap.innerFaceIndex face)).trans
    ((congrArg appended.faces position).trans
      ((Stokes.Triangulation.append_right count (collar.count - 3 + 1)
        filled.rows.mesh closed.inward.val face).trans native))
  exact (cap.indexed_face (cap.innerFaceIndex face)).trans
    (congrArg (VertexSewing.OrientedTriangle.map cap.labels) original)

end PreparedCapAt

/-- Locate the original branch pole in the same mapped cap's retained inner filling.

The saved balanced preparation provides winding for its original collar.
The query consumes the original cap's word and filling at that collar,
with its native face usable at the original appended cap position.
-/
def locateOrigin (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (atLeastTwo : 2 ≤ sheets) :
    cap.subdivisionTail.fillingTail.inner.2.val.1.Location (0 : Canonical) := by
  let polygon := G.polygon
  let collar := G.collar
  let original := G.result.1
  let filled := cap.subdivisionTail.fillingTail.inner
  have winding : InnerWordWinding polygon collar :=
    Eq.mp (congrArg (fun actual : ParameterPath.Polygon.Collar polygon _ =>
      InnerWordWinding polygon actual) G.result_collar) (original.property.2.2.2.2.2.2 atLeastTwo)
  exact InnerFilling.locateOrigin filled.2 filled.1.property winding

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
