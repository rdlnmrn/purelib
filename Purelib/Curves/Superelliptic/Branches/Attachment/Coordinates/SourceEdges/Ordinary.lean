module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.SourceEdges
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.HostSample
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Original ordinary occurrences of signed attached source edges -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
  {selected remaining : List (List (OrientedEdge fineRealized.vertices.count))}
  (caps : Caps saved fine fineRealized)
  (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
  (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
    selected remaining caps.counts.count (rowTriangles fineRealized caps))

namespace SourceQuery

variable {fineRealized caps assembly family}
  {coordinates : fine.2.val.Coordinates}
  {source : SourceEdge family.attachment.triangles.length}
  {time : Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- Read the original ordinary query from the same attached query at its original signed clocks.

The exact face equation of the preimage determines the saved decoder
branch. The whole-face query is read from the supplied result.
-/
def readOrdinary (query : SourceQuery fineRealized caps coordinates assembly family source time unit)
    (strict : source.source.val < assembly.count) :
    Coordinates.SourceQuery fine.2.val coordinates assembly
      (FamilyPreparation.ordinaryPreimage family source strict).val time unit :=
  let native := FamilyPreparation.ordinaryPreimage family source strict
  let decoded := SourceQuery.decode_source fineRealized caps coordinates assembly family query native.val.source
    (FamilyPreparation.ordinaryPreimage_index family source strict)
  SourceQuery.ordinary fineRealized caps coordinates assembly family query decoded

end SourceQuery

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
