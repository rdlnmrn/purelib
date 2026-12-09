module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.AtRow
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.SourcePositions
import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Transport

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Canonical
import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges

public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Ordinary
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Approximation.Gaussian.Equivalence

/-! # Named images of the attached cap and its original ordinary outer side -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open PuncturedFaces
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.SpatialRefinement (FineWords)
open Collar.SeparatedBalancedPreparation (AnnularQuery PreparedCap)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- Select both attached sources with the face and corner receipts of this retained row. -/
def prepareOuterSourcesAt
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (capFamily : Fin caps.counts.count)
    (index : let hole := Fin.cast caps.counts.count_eq capFamily
      Fin (saved.2.2.get hole).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) :
    OuterSourcesAt fineRealized caps assembly family capFamily index fan := by
  let hole := Fin.cast caps.counts.count_eq capFamily
  let row := saved.2.2.get hole
  let cap := caps.get hole
  let positions := @Exteriors.HoleBoundary.CollarPreparation.prepareOuterSourcePositions
    sheets DegreeShape curve neighborhoods higher original domains prepared.faces prepared.frames prepared.edges
    prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
    realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
    fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
    caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) row
    (caps.counts.size_eq hole).symm cap index fan fineRealized.meshes assembly
  exact family.prepareOuterSourcesFromPositions capFamily positions

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
