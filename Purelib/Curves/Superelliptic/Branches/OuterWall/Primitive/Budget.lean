module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Matching
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.BudgetContact.Equality
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.Swap

/-! # Transfer the outer fan budget to every actual mixed attached contact -/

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

section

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
/-- Read the allowance at the original host and fan located by this contact. -/
public theorem MixedOuterLocation.mismatch_le_of_fanBudget : LocatedMixedContactBound := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested
    squareAt saved fine fineRealized caps attached coordinates contact located ordinary order
    ordinaryValues capValues target paid
  exact (located.outerFanMismatch_eq coordinates ordinary order ordinaryValues capValues).trans_le paid

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end

section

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
/-- The exact outer fan allowances pay both original mixed contact orientations. -/
public theorem mixed_contact_mismatch_le : MixedContactBound := by
  intro sheets DegreeShape curve neighborhoods higher original domains prepared realized start requested
    squareAt saved fine fineRealized caps attached coordinates ordinaryValues capValues target paid
    family contact ordered mixed
  let values := family.cornerValues ordinaryValues capValues
  refine contact.mismatch_le_of_prefix_first attached.1.count values target ordered mixed ?_
  intro actual first last order
  let located := locateMixedOuterContact attached actual first last order
  let row := located.1
  let position := located.2.2.val.val
  exact MixedOuterLocation.mismatch_le_of_fanBudget coordinates located first order.1
    ordinaryValues capValues target
    (paid row position.1 position.2)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
