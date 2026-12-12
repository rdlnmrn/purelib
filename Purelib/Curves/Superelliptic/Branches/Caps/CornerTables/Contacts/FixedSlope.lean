module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts.Attached
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCap.FixedSlope
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Native
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Contact payments on a cut with the original fixed-slope cap tables -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact sourceContacts sourceContacts_cyclic)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Pay every original cut contact on the retained ordinary and fixed-slope cap values.

The ordinary prefix uses its own cut payment. The cap suffix uses the
retained row payments at the cap table's actual stage. Each mixed contact
reads its original fan in either signed orientation.
-/
public theorem FixedSlopeTables.attached_cut_mismatch_le
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {sampleStage depth : Nat} (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (attached : AttachmentPreparation fineRealized caps)
    {coordinates : fine.2.val.Coordinates}
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 coordinates}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : PuncturedFaces.CellMeshes.InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat} {models : Coordinates.LeafModels
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates inverse current ordinaryStart}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (ordinary : Coordinates.OrdinaryCutPayment
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior target)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1) (positive : 0 < target)
    (outer : ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole target) :
    let family := attached.family
    let ordinaryValues := ordinary.cornerValues attached.assembly
    let capValues := tables.primitiveTables
    ∀ (_ : ∀ (row : Fin caps.counts.count)
      (index : let hole := Fin.cast caps.counts.count_eq row
        Fin (saved.2.2.get hole).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
      OuterFanBudget attached ordinaryValues (fun row face => capValues.get row face) row index fan target)
      {indices : List (Fin family.attachment.triangles.length)}
      {boundary : List (OrientedEdge (fineRealized.vertices.count + caps.counts.total))}
      {patch : CutPatch family.attachment.indexed.triangulation.faces indices boundary}
      (cut : CutPatch.Assembly family.attachment.indexed.triangulation.faces patch)
      (contact : SourceContact family.attachment.indexed.triangulation.faces),
      contact ∈ sourceContacts cut →
      contact.mismatch (family.cornerValues ordinaryValues fun row face => capValues.get row face) ≤ target := by
  intro family ordinaryValues capValues mixedPaid indices boundary patch cut contact included
  have order := sourceContacts_cyclic cut contact included
  exact PrimitiveCornerTables.attached_contact_mismatch_le_of_rows attached ordinary capValues ordered positive
    mixedPaid contact order (fun left right =>
      tables.attached_cap_contact_mismatch_le attached ordinaryValues positive outer contact left right order)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
