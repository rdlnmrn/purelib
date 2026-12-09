module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Word
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Surface.Cut.ClosedCycles
import Purelib.Data.Rat.Fraction

/-! # Normalized cycle rows of the actual retained closed cut polygon -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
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

/-- Build the exact word, normalization and projected cycle rows on the supplied closed cut.

Each stage consumes the value retained by the preceding stage. The
polygon supplies the original ordered sides and anchor.
-/
public def prepareCutCycles (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor :=
  let word := perimeter.prepareCutWord closed coordinates polygon
  let normal := word.normalize
  ⟨word, normal, normal.prepareCycles polygon.patch.cut.closed⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
