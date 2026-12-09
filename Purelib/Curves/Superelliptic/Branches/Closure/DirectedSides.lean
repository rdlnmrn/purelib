module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.DirectedBoundary
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Targets
import Purelib.Topology.Surface.DiskClosure.DirectedSides
import Purelib.Data.Rat.Fraction

/-! # Directed side ownership of the retained closed curve incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary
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

/-- Every original directed side of the saved closed curve incidence has a unique occurrence.

The finite branch-capped source retains its complete edge uniqueness
and its reduced original residual frame. Each appended native radial
or rim side uses the actual saved fine frame source and sheet.
-/
public theorem closed_edgeOccurrences_nodup (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) :
    (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup := by
  have finiteUnique := Caps.edgeOccurrences_nodup attached.1.val coordinates
  exact closed.edgeOccurrences_nodup perimeter.componentWordAt_reordering finiteUnique
    (attached.frame_reverse_absent finiteUnique)
    (fun {_ _ _ _} equal => perimeter.componentWordAt_start_owner equal)
    (fun {_ _ _ _} equal => perimeter.componentWordAt_finish_owner equal)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
