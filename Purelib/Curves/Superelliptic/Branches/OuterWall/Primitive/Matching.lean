module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Contact
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.MixedLocation
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Matching.FixedFan
import Purelib.Data.Fin.Cyclic.Successor

/-! # Compare an actual located mixed contact with its original fan and host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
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
/-- A located mixed contact reads exactly the original ordinary and fan increments.

The locator is tied to the actual attached contact. Its saved row and fan
choose the original ordinary host, with the same face index and ordered
corners in the two supplied primitive tables.
-/
public theorem MixedOuterLocation.mismatch_eq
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
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3) :
    let position := located.2.2.val.val
    OuterFanMismatchAt attached located.1 position.1 position.2 ordinaryValues capValues contact := by
  intro position
  exact outerSourcesAt_mismatch_of_right attached coordinates located.1 position.1 position.2
    ordinaryValues capValues contact ordinary order (MixedOuterLocation.right_eq_capSource located)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
