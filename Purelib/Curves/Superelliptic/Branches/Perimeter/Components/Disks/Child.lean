module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.DisksChild.Position
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.Edges
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.ChildEdge
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Read the original signed child edge from the retained disk rim -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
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

/-- The retained closed rim slot identifies the original capped signed child edge.

The supplied position reads the same component and original round.
The actual fine occurrence and propagated incoming label agree with the
coarse child's readback in the capped vertex bank.
-/
public theorem childRimPosition_edge (perimeter : attached.Perimeter)
    (oldOccurrences : oldSources.SourceOccurrences) (source : Fin oldSources.positions.length)
    (child : Fin (2 ^ fine.1)) (sheet : Fin sheets)
    (located : perimeter.ChildSourcePosition oldOccurrences source child sheet) :
    (perimeter.componentWordAt located.val.1).get
      (perimeter.childRimPosition oldOccurrences source child sheet located) =
      attached.childEdge oldOccurrences source child sheet := by
  let index := FrameSources.refinementSource oldSources attached.2.1 source child
  let label := ((oldOccurrences.get source).childSheetTransport fine.2.val child).forward sheet
  have rim := perimeter.sourcePosition_edge (source := index) (sheet := label) located
  exact rim.trans (attached.childEdge_occurrence oldOccurrences source child sheet).symm

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
