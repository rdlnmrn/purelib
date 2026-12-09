module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Matching
import Purelib.Data.Fin.Cyclic.Successor

/-! # Allowances for the original mixed outer contacts -/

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
/-- The allowance of the original located host and fan bounds that mixed contact. -/
@[expose] public def LocatedMixedContactBound : Prop :=
  ∀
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
    (target : Rational)
    (paid : let position := located.2.2.val.val
      OuterFanBudget attached ordinaryValues capValues located.1 position.1 position.2 target),
    contact.mismatch (attached.family.cornerValues ordinaryValues capValues) ≤ target

set_option cleanup.letToHave false in
/-- Every positive mixed attached contact is bounded by the common outer fan allowance.

The two attached sources choose the actual original host and fan regardless
of their order in the contact. The bound uses the same two supplied tables
as the retained attachment.
-/
@[expose] public def MixedContactBound : Prop :=
  ∀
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
    (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    (target : Rational)
    (paid : ∀ (capFamily : Fin caps.counts.count)
      (index : let hole := Fin.cast caps.counts.count_eq capFamily
        Fin (saved.2.2.get hole).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
      OuterFanBudget attached ordinaryValues capValues capFamily index fan target),
    let family := attached.family
    ∀ (contact : SourceContact family.attachment.indexed.faces),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      ((contact.left.source.val < attached.assembly.count ∧ attached.assembly.count ≤ contact.right.source.val) ∨
        (contact.right.source.val < attached.assembly.count ∧ attached.assembly.count ≤ contact.left.source.val)) →
      contact.mismatch (family.cornerValues ordinaryValues capValues) ≤ target

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
