module

public import Purelib.Curves.Superelliptic.Branches.Closure.Cut
import Purelib.Topology.Surface.Cut.BoundaryPairs.Closed
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.Data.Rat.Fraction

/-! # Complete pairing of the same retained closed curve cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Pair both occurrences of each exposed side of the same retained closed cut.

The directed uniqueness and empty boundary are the actual saved closed
incidence's certificates. The procedure reads the original cut label
projection and ordered boundary directly.
-/
public def prepareCutPairing (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    {paired : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary //
      paired.boundary = []} :=
  BoundaryPairs.SewingForest.SinglePolygon.prepareClosedPairing
    closed.2.val.attachment.indexed.triangulation closed.2.property
    (perimeter.closed_edgeOccurrences_nodup closed coordinates) polygon

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
