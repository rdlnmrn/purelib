module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan.Rim
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # The original signed subdivision of a retained indexed fan face -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Data.Nat.Subtraction (add_sub_cancel_left)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {oldSides : realized.SidePreparation} {oldAssembly : Incidence realized.meshes}
  {oldBoundary : oldAssembly.BoundaryPreparation oldSides.sides}
  {coarseSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}

/-- Prepare the same native signed rim word used by the selected fan face.

The supplied dyadic interval vector can be shared by face queries. The
original rim lookup is passed as a value and supplies the same source,
child and signed sheet in the exact supplied fine exterior.
-/
def prepareFaceRimWord {perimeter : attached.Perimeter} {component : perimeter.Component}
    {index : Fin (perimeter.componentWord component).length} {address : perimeter.FaceAddress component index}
    (coarseOccurrences : coarseSources.SourceOccurrences)
    (rim : perimeter.FaceRimSource component address coarseOccurrences)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    Occurrence.Subdivision fineRealized.sewn.1 (coarseOccurrences.get rim.val.1) fine.1 rim.val.2.2 intervals :=
  Occurrence.prepareSubdivision (source := prepared.refined) (fine := fine.2.val)
    (exteriors := realized.sewn.1) fineRealized.sewn.1 fine.2.property.2.1
    (coarseOccurrences.get rim.val.1) fine.1 (add_sub_cancel_left _ _).symm rim.val.2.2 .first .last rfl rfl
    intervals intervalsRead

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
