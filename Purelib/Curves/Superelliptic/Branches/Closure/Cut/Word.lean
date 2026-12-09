module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Pairing
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed
import Purelib.Data.Rat.Fraction

/-! # The ordered word of the actual retained closed polygon -/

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

/-- Pair the same supplied closed polygon and retain its exact cyclic word.

The original cut-side pairing is built once. The retained word restores
the cut boundary order with the original labels and occurrence identities.
-/
public def prepareCutWord (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary :=
  ClosedCutWord.ofPairing (perimeter.prepareCutPairing closed coordinates polygon)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
