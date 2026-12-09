module

import Purelib.Curves.Superelliptic.Branches.Closure.Dual
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Topology.Surface.Sewing.SewingForest.Attachment
import Purelib.Curves.Superelliptic.Branches.Closure.DirectedSides
import Purelib.Data.Rat.Fraction

/-! # The original sole cut polygon of the retained closed curve incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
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

/-- Select the actual sole polygon of a closed forest using the same retained finite cut.

The original finite assembly gives the source paths and every appended
disk face joins via its native rim. Exact closed directed-side
ownership certifies the supplied forest's own retained patch.
-/
public def closedSinglePolygon (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces) :
    SewingConnected.SewingForest.SinglePolygon forest :=
  SewingConnected.SewingForest.singlePolygon_of_paths forest
    (perimeter.closed_edgeOccurrences_nodup closed coordinates)
    (closed.sourceIndex (SewingConnected.SewingTree.firstFace finite.patch.tree))
    (perimeter.closed_dual_paths closed finite)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
