module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.Attachment.Images.Readback
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Data.Fin.Family

/-! # Image readback at the original ordinary attachment occurrence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.SourceQuery

set_option cleanup.letToHave false in
/-- Reading the native ordinary attachment query preserves both stored image programs.

The stored decoder equality transports the original bounded face query
at its same two clocks. Both image channels read the original programs
of that transported query.
-/
public theorem ordinary_image
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {saved : realized.Collars start requested} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    {source : SourceEdge family.attachment.triangles.length}
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (query : SourceQuery fineRealized caps coordinates assembly family source time unit)
    {index : Fin assembly.count} (decoded : query.1.val = .inl index) :
    let actual := ordinary fineRealized caps coordinates assembly family query decoded
    FaceQuery.image fineRealized caps coordinates assembly family query =
      (CoherentNamed.ofApproximation actual.get.input.toApproximation,
        CoherentNamed.ofApproximation actual.get.geometric.toApproximation) := by
  let clock := source.clocks time
  let inside := source.clocks_unit unit
  let Position := Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes)
  let At (position : Position) := QueryAt fineRealized caps coordinates assembly family position
    clock.1 clock.2 inside.1 inside.2
  let read (position : Position) (actual : At position) :=
    QueryAt.image fineRealized caps coordinates assembly family (position := position) actual
  have transported {first last : Position} (same : first = last) (actual : At first) :
      read first actual = read last (Eq.mp (congrArg At same) actual) := by
    cases same
    rfl
  exact (FaceQuery.image_eq fineRealized caps coordinates assembly family query).trans
    ((transported decoded query.2).trans
      ((QueryAt.image_inl fineRealized caps coordinates assembly family _).trans
        (congrArg (fun actual =>
          (CoherentNamed.ofApproximation actual.get.input.toApproximation,
            CoherentNamed.ofApproximation actual.get.geometric.toApproximation))
          (ordinary_eq fineRealized caps coordinates assembly family query decoded).symm)))

end LiftedMeshes.VertexPreparation.Collars.Caps.SourceQuery
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
