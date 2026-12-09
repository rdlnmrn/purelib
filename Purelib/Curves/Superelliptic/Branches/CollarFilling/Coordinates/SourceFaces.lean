module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Fin.Family
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Riemann.Branches.ClearSheetContinuation

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-!
# Original source faces of the retained cap

Read the same appended face and its image under the saved cap labels.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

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
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square} {budget : Fraction.Rational}
  {path : ParameterPath overlaps budget} {polygon : Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions} {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat}
  {blockSizes : Nat → Nat} {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes}
  {block : Fin blockCount} {blockSize_eq : collar.count = blockSizes block.val}

/-- Read the same structural source face of a saved mapped cap occurrence. -/
public def sourceFace
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) : Stokes.OrientedTriangle (refinedVertexCount collar.count cap.interior) :=
  cap.subdivisionTail.fillingTail.closureTail.sourceFaces (Fin.cast cap.triangles_length index)

/-- The saved final Indexed face is exactly that source face through the same retained final label vector. -/
public theorem indexed_face
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) :
    cap.indexed.faces index = VertexSewing.OrientedTriangle.map
      cap.subdivisionTail.fillingTail.closureTail.labelledResult.2.1.2.val (cap.sourceFace index) := by
  let result := cap.subdivisionTail.fillingTail.closureTail.labelledResult
  let original := Fin.cast cap.triangles_length index
  have restored : Fin.cast result.triangles_length.symm original = index := Fin.ext rfl
  exact (congrArg result.indexed.faces restored).symm.trans (result.2.2.2.property.1 original)

/-- The same saved structural face lies at the original append position of annular and inner faces. -/
public theorem sourceFace_append
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin cap.triangles.length) :
    cap.sourceFace index =
      (Stokes.Triangulation.append
        (Fin.Family.total collar.count (fun _ => cap.interior + 2)) (collar.count - 3 + 1)
        cap.subdivisionTail.fillingTail.rows.mesh
        cap.subdivisionTail.fillingTail.closureTail.inward.val).faces
          (Fin.cast cap.triangles_length index) := by
  let outer := cap.subdivisionTail
  let filled := outer.fillingTail
  let closed := filled.closureTail
  let original := Fin.cast cap.triangles_length index
  have cached := (closed.closed.property.2 original).symm
  have closure := congrArg
    (fun mesh : Stokes.Triangulation (refinedVertexCount collar.count cap.interior)
      (Fin.Family.total collar.count (fun _ => cap.interior + 2) + (collar.count - 3 + 1)) =>
        mesh.faces original) closed.closed.property.1
  have retained := InnerFilling.closeRefinedBoundary_faces polygon collar
    filled.inner.1.val filled.inner.1.property filled.inner.2 cap.interior filled.rows
    filled.cut.val filled.cut.property filled.pair.val filled.pair.property
    filled.cancelled.val filled.cancelled.property
    closed.inward.val closed.inward.property closed.outerEdges.val closed.innerEdges.val
    closed.outerEdges.property closed.innerEdges.property original
  exact cached.trans (closure.trans retained)

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
