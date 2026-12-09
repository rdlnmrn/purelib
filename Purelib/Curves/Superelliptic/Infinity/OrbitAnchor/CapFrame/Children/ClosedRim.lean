module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.CapFrame.Children.Comparison
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.DiskClosure.Rim
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.Edges
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The paid child images at the original installed infinity disk rim -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame

open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open BranchGrid (Framed)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {source : BoundaryGrid.Source neighborhoods higher} {domains : Framed.ChartDomains source}
  {prepared : BoundaryGrid.Meshes domains.val} {realized : BoundaryGrid.Realized prepared}
  {collarStart : Nat} {collarRequest : Rational}
  {collars : Collars (domains := domains) realized collarStart collarRequest}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Collars.Caps collars fine fineRealized}
  {attached : Collars.Caps.FrameAttachment fineRealized caps}

/-- Both paid image comparisons use the signed child opposite this installed disk face.

The capped comparison and rim location read the same original fine source
and propagated incoming sheet. Side one of the selected closed face reverses
the comparison edge after the original vertex inclusion.
-/
public theorem comparedChild_rimSide
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {paid : Named × Named}
    (compared : RefinedChildImages attached.1.val.family.attachment.indexed.triangulation.boundary paid)
    {fineSource : Fin attached.2.1.positions.length} {sheet : Fin sheets}
    (located : perimeter.SourcePosition fineSource sheet)
    (edgeRead : compared.edge.val = VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (fineRealized.identified.occurrenceEdge (attached.2.2.get fineSource) sheet)) :
    let index := perimeter.componentSourcePosition (perimeter.decomposition.components.get located.val.1)
      located.val.2 fineSource
    (closed.2.val.attachment.indexed.triangulation.faces
      (closed.rimFace located.val.1 index)).edge 1 =
      (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length)
        compared.edge.val).reverse := by
  let index := perimeter.componentSourcePosition (perimeter.decomposition.components.get located.val.1)
    located.val.2 fineSource
  let image (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
    (VertexSewing.OrientedEdge.map (Fin.castAdd perimeter.decomposition.components.length) edge).reverse
  have same := perimeter.sourcePosition_edge (source := fineSource) (sheet := sheet) located
  exact (closed.rimFace_side located.val.1 index).trans (congrArg image (same.trans edgeRead.symm))

end BoundaryGrid.SourcePayments.Radial.ChartOrbitCapFrame
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
