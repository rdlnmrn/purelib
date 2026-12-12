module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment.Attachment
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts.Cap
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments.Tables
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # One common allowable mismatch on the actual ordinary and cap cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact sourceContacts sourceContacts_cyclic)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Pay a cyclic contact from the supplied packed cap values and the retained ordinary cut payment.

The split uses the two original source positions. Mixed contacts pay
their original fan in either direction. A contact internal to the cap
suffix uses the supplied loss bound on those same cap values.
-/
public theorem attached_contact_mismatch_le_of_rows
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
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (ordinary : Coordinates.OrdinaryCutPayment
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior target)
    (capValues : caps.PrimitiveCornerTables)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1) (positive : 0 < target) :
    let family := attached.family
    let ordinaryValues := ordinary.cornerValues attached.assembly
    ∀ (_ : ∀ (row : Fin caps.counts.count)
      (index : let hole := Fin.cast caps.counts.count_eq row
        Fin (saved.2.2.get hole).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
      OuterFanBudget attached ordinaryValues (fun row face => capValues.get row face) row index fan target)
      (native : SourceContact family.attachment.indexed.triangulation.faces),
      (native.left.last = cyclicSuccessor (by decide) native.left.first ∧
        native.right.last = cyclicSuccessor (by decide) native.right.first) →
      (attached.assembly.count ≤ native.left.source.val →
        attached.assembly.count ≤ native.right.source.val →
        native.mismatch (family.cornerValues ordinaryValues fun row face => capValues.get row face) ≤ target) →
      native.mismatch (family.cornerValues ordinaryValues fun row face => capValues.get row face) ≤ target := by
  intro family ordinaryValues mixedPaid native order capPaid
  let contact := native.onFaces family.attachment.indexed.triangulation_faces
  change contact.mismatch _ ≤ target
  rcases Nat.lt_or_ge contact.left.source.val attached.assembly.count with left | left
  · rcases Nat.lt_or_ge contact.right.source.val attached.assembly.count with right | right
    · have injective : Function.Injective (Fin.castAdd caps.counts.total :
          Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total)) :=
        fun _ _ equal =>
          Fin.ext (congrArg (fun index : Fin (fineRealized.vertices.count + caps.counts.total) => index.val) equal)
      exact ordinary.attached_contact_mismatch_le attached.assembly ordered positive.le injective family
        (rowIndexed fineRealized caps) contact left right order _
        (family.cornerValues_ordinary ordinaryValues fun row face => capValues.get row face)
    · exact mixed_contact_mismatch_le attached coordinates ordinaryValues
        (fun row face => capValues.get row face) target mixedPaid contact order (Or.inl ⟨left, right⟩)
  · rcases Nat.lt_or_ge contact.right.source.val attached.assembly.count with right | right
    · exact mixed_contact_mismatch_le attached coordinates ordinaryValues
        (fun row face => capValues.get row face) target mixedPaid contact order (Or.inr ⟨right, left⟩)
    · exact capPaid left right

set_option cleanup.letToHave false in
/-- Every cyclic contact of the attached family pays from the same original ordinary and cap tables.

The original chart payments apply to either order of a mixed contact.
Both corners preserve their native order even when the contact comes from
a pair of exposed cut edges.
-/
public theorem attached_contact_mismatch_le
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
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (ordinary : Coordinates.OrdinaryCutPayment
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior target)
    {branchStage : Nat} {primitives : caps.BranchPrimitives rows branchStage} {corners : caps.CornerBanks}
    (payments : PrimitiveRowPayments primitives corners target) (floor : Nat)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1) (positive : 0 < target) :
    let family := attached.family
    let ordinaryValues := ordinary.cornerValues attached.assembly
    let capValues := payments.prepareCornerTables floor
    ∀ (_ : ∀ (row : Fin caps.counts.count)
      (index : let hole := Fin.cast caps.counts.count_eq row
        Fin (saved.2.2.get hole).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
      OuterFanBudget attached ordinaryValues (fun row face => capValues.get row face) row index fan target)
      (contact : SourceContact family.attachment.indexed.triangulation.faces),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      contact.mismatch (family.cornerValues ordinaryValues fun row face => capValues.get row face) ≤ target := by
  intro family ordinaryValues capValues mixedPaid native order
  exact attached_contact_mismatch_le_of_rows attached ordinary capValues ordered positive mixedPaid native order
    (fun left right =>
      (attached_cap_contact_mismatch_lt attached payments ordinaryValues floor positive
        (native.onFaces family.attachment.indexed.triangulation_faces) left right order).le)

set_option cleanup.letToHave false in
/-- Every enumerated seam of the attached cut uses the same common mismatch allowance.

The saved ordinary cut payment provides the original prefix values. The
cap payment provides one common observation stage for the entire suffix.
The mixed fan allowances refer to those same two tables. Every seam of the
supplied cut therefore uses the native corner order of its stored sources.
-/
public theorem attached_cut_mismatch_le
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
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {internal : coordinates.InternalContacts}
    {exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 coordinates retained}
    {target : Rational} (ordinary : Coordinates.OrdinaryCutPayment
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior target)
    {branchStage : Nat} {primitives : caps.BranchPrimitives rows branchStage} {corners : caps.CornerBanks}
    (payments : PrimitiveRowPayments primitives corners target) (floor : Nat)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1) (positive : 0 < target) :
    let family := attached.family
    let ordinaryValues := ordinary.cornerValues attached.assembly
    let capValues := payments.prepareCornerTables floor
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
  exact attached_contact_mismatch_le attached ordinary payments floor ordered positive mixedPaid contact
    (sourceContacts_cyclic cut contact included)

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
