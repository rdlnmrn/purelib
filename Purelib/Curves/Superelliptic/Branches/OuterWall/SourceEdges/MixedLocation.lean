module

import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Contact
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Data.Fin.Cyclic.Successor

/-! # Locate the original outer fan of an attached mixed source contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The native cap occurrence and fan of a mixed attached source contact.

The occurrence embeds back to the contact's original cap side. The
positive corner order accompanies its exact annular row and fan.
-/
@[expose] public def MixedOuterLocation (attached : AttachmentPreparation fineRealized caps) :
    (contact : SourceContact attached.family.attachment.indexed.faces) → Type :=
  let family := attached.family
  fun contact => (row : Fin caps.counts.count) ×
    (edge : SourceEdge (rowTriangles fineRealized caps row).length) ×
      {located : caps.OuterSideLocation row edge.source edge.first //
        family.embedSource (.inr ⟨row, edge⟩) = contact.right ∧
          edge.last = cyclicSuccessor (by decide) edge.first}

/-- Recover the exact outer fan of a cut contact with its ordinary face on the left.

The attached face decoder supplies the complete native cap occurrence.
The stored prefix inequalities and positive corner order carry the
original contact into the existing geometric fan locator.
-/
public def locateMixedOuterContact (attached : AttachmentPreparation fineRealized caps)
    (contact : SourceContact attached.family.attachment.indexed.faces)
    (ordinary : contact.left.source.val < attached.assembly.count)
    (appended : attached.assembly.count ≤ contact.right.source.val)
    (order : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    MixedOuterLocation attached contact := by
  let family := attached.family
  let original := family.ordinaryPreimage contact.left ordinary
  let capSide := family.readAppendedSource contact.right appended
  let row := capSide.val.1
  let edge := capSide.val.2
  have firstOrder : original.val.last = cyclicSuccessor (by decide) original.val.first := order.1
  have secondOrder : edge.last = cyclicSuccessor (by decide) edge.first :=
    family.readAppendedSource_cyclic contact.right appended order.2
  let located := locateOuterContact (caps := caps) attached original.val row edge
    contact original.property capSide.property firstOrder secondOrder
  exact ⟨row, edge, located, capSide.property, secondOrder⟩

/-- The located native cap edge is exactly the contact's attached right side. -/
public theorem MixedOuterLocation.right_eq_capSource
    {attached : AttachmentPreparation fineRealized caps}
    {contact : SourceContact attached.family.attachment.indexed.faces}
    (located : MixedOuterLocation attached contact) :
    let family := attached.family
    let row := located.1
    let cap := caps.get (Fin.cast caps.counts.count_eq row)
    let position := located.2.2.val.val
    contact.right = family.capOuterSource row (cap.annularIndex position.1 position.2.castSucc) :=
  located.2.2.property.1.symm.trans
    (locatedOuterSide_capSource attached located.1 located.2.1
      located.2.2.val located.2.2.property.2)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
