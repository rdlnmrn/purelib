module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Matching
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation
import Purelib.Data.Fin.Cyclic.Successor

/-! # The budget at the located original mixed contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

set_option cleanup.letToHave false in
/-- The original located contact has the same squared mismatch as its saved outer fan. -/
public theorem MixedOuterLocation.outerFanMismatch_eq
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {attached : AttachmentPreparation fineRealized caps}
    (coordinates : fine.2.val.Coordinates)
    {contact : SourceContact attached.family.attachment.indexed.faces}
    (located : MixedOuterLocation attached contact)
    (ordinary : contact.left.source.val < attached.assembly.count)
    (order : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    :
    let position := located.2.2.val.val
    contact.mismatch (attached.family.cornerValues ordinaryValues capValues) =
      outerFanMismatch attached ordinaryValues capValues located.1 position.1 position.2 :=
  located.mismatch_eq coordinates ordinary order ordinaryValues capValues

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
