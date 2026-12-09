module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FaceQueries.Decoding
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Data.Fin.Family

/-! Actual final attachment faces retain one original ordinary or saved
cap query. The original saved family decoder chooses the same bounded
face occurrence; no face search or analytic matching certificate is used. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- The original point-query type of an actual retained final source or cap occurrence. -/
@[expose] def QueryAt
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (position : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes))
    (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : Type 2 :=
  Sum.elim (α := Fin assembly.count)
    (β := Fin.Family.Coordinate caps.counts.count family.sizes)
    (γ := Type 2)
    (fun (original : Fin assembly.count) =>
      ULift.{2} (PuncturedFaces.CellMeshes.Refinement.Coordinates.FaceQuery fine.2.val coordinates
        assembly original outer inner outerUnit innerUnit))
    (fun (capPosition : Fin.Family.Coordinate caps.counts.count family.sizes) =>
      let hole := Fin.cast caps.counts.count_eq capPosition.1
      let row := saved.2.2.get hole
      Collar.SeparatedBalancedPreparation.FaceQuery row.geometry (caps.get hole)
        (Fin.cast (family.size_eq capPosition.1) capPosition.2) outer inner outerUnit innerUnit) position

/-- A query of one saved final face retains its exact original family position and actual original query. -/
@[expose] def FaceQuery
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation
      (Fin.castAdd caps.counts.total) selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (index : Fin family.attachment.triangles.length) (outer inner : Fraction.Rational)
    (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) : Type 2 :=
  (position : {actual : Sum (Fin assembly.count) (Fin.Family.Coordinate caps.counts.count family.sizes) //
    actual = BoundaryCaps.Attachment.FamilyPreparation.decode assembly.count caps.counts.count family index}) ×
    QueryAt fineRealized caps coordinates assembly family position.val outer inner outerUnit innerUnit

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
