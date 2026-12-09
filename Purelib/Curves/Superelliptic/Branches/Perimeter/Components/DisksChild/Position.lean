module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Data.Rat.Fraction

/-! # Position of an original signed child in the retained disk rim -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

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
  {oldSources : oldBoundary.FrameSources domains.val.frame domains.val.exterior}

/-- The position in the retained return of the original coarse signed child. -/
public abbrev ChildSourcePosition (perimeter : attached.Perimeter)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets) :=
  perimeter.SourcePosition (FrameSources.refinementSource oldSources attached.2.1 source child)
    (((oldOccurrences.get source).childSheetTransport fine.2.val child).forward sheet)

/-- Locate the original coarse child in the saved component and orbit round.

The fine signed index and propagated sheet are drawn from the original
refinement of the actual supplied source.
-/
public def locateChild (perimeter : attached.Perimeter) (positions : perimeter.decomposition.Positions)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets) :
    perimeter.ChildSourcePosition oldOccurrences source child sheet :=
  perimeter.locateSource positions (FrameSources.refinementSource oldSources attached.2.1 source child)
    (((oldOccurrences.get source).childSheetTransport fine.2.val child).forward sheet)

/-- Read the exact original rim slot of an already selected child occurrence. -/
public abbrev childRimPosition (perimeter : attached.Perimeter)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets)
    (located : perimeter.ChildSourcePosition oldOccurrences source child sheet) :
    Fin (perimeter.componentWordAt located.val.1).length :=
  perimeter.componentSourcePosition (perimeter.decomposition.components.get located.val.1)
    located.val.2 (FrameSources.refinementSource oldSources attached.2.1 source child)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
