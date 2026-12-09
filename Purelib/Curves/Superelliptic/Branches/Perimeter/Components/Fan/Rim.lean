module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Data.Rat.Fraction

/-! # The original signed coarse source of a retained indexed fan face -/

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

/-- Read the original fine incoming sheet of one retained fan face. -/
@[expose] def faceIncoming (perimeter : attached.Perimeter) (component : perimeter.Component)
    {index : Fin (perimeter.componentWord component).length} (address : perimeter.FaceAddress component index) :
    Fin sheets := (perimeter.incoming.values address.val.2).forward (component.2.get address.val.1)

/-- The corresponding original coarse source, ordered child and native source sheet of a retained face.

The two readbacks preserve that same signed fine occurrence and the
incoming sheet of the original return round. No boundary search is needed.
-/
@[expose] def FaceRimSource (perimeter : attached.Perimeter) (component : perimeter.Component)
    {index : Fin (perimeter.componentWord component).length} (address : perimeter.FaceAddress component index)
    (coarseOccurrences : coarseSources.SourceOccurrences) : Type :=
  {value : Fin coarseSources.positions.length × Fin (2 ^ fine.1) × Fin sheets //
    FrameSources.refinementSource coarseSources attached.2.1 value.1 value.2.1 = address.val.2 ∧
    ((coarseOccurrences.get value.1).childSheetTransport fine.2.val value.2.1).forward value.2.2 =
      perimeter.faceIncoming component address}

/-- Decode this fan face into its own original signed coarse occurrence and local incoming sheet.

The existing ordered refinement index gives the same parent and child.
Its signed strict-prefix permutation is inverted at the actual fine sheet.
-/
def faceRimSource (perimeter : attached.Perimeter) (component : perimeter.Component)
    {index : Fin (perimeter.componentWord component).length} (address : perimeter.FaceAddress component index)
    (coarseOccurrences : coarseSources.SourceOccurrences) :
    perimeter.FaceRimSource component address coarseOccurrences :=
  let decoded := FrameSources.refinementCoordinates coarseSources attached.2.1 address.val.2
  let occurrence := coarseOccurrences.get decoded.1
  let sheet := perimeter.faceIncoming component address
  let action := occurrence.childSheetTransport fine.2.val decoded.2
  ⟨⟨decoded.1, decoded.2, action.backward sheet⟩,
    FrameSources.refinementSource_coordinates coarseSources attached.2.1 address.val.2,
    action.forward_backward sheet⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
