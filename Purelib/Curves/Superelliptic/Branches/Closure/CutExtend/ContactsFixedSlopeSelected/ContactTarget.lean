module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsFixedSlope.Selected
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Curves.Superelliptic.Branches.Closure.Cut.ExposedContactsFixedSlope.Selected
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRimPayment.Assembly

/-! # Pay one shared target on the original selected closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact sourceContacts ContactBank)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Bound the internal and exposed contacts at a shared positive target.

The internal bank and exposed pairing belong to the original retained
polygon. Both bounds read the same ordinary, cap, and disk corners.
The exposed contact bound uses the original internal bank's local allowance.
-/
public theorem selectedFixedSlope_closed_contacts_paid
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    (depth : Nat)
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
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let patch := whole.2.patch
    ∀ (target : Rational) (_ : 0 < target) (bank : ContactBank patch.assembly)
      {pairing : ProjectedEdgePairing patch.cut.vertexLabels patch.cut.boundary}
      (contacts : BoundaryContactBank patch.cut pairing)
      (_ : contacts = BoundaryContactBank.build patch.cut pairing),
      let allowance := bank.perContactAllowance target
      ∀ (selected : FixedSlopeContactSelection (frame := frame) caps rows depth allowance)
        (ordinary : Coordinates.OrdinaryCutPayment
          (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior allowance),
        (∀ (component : Fin perimeter.decomposition.components.length)
          (position : Fin (perimeter.componentWordAt component).length),
          let packet := perimeter.decomposition.components.get component
          let address := perimeter.componentSourceAt packet position
          let occurrence := attached.2.2.get address.val.2
          let host := componentOrdinaryHost (attached := attached) perimeter component position
          let corners := diskValues component (Fin.cast (closed.1.get component).word_length.symm position)
          let polynomial := (ordinary.2.2.atHost occurrence.face host).primitive.value
          let point := (fine.2.val.mesh occurrence.face).vertices.coordinate
          normSq ((corners 2 - corners 1) + (polynomial.eval (point host.edge.finish) -
            polynomial.eval (point host.edge.start))) ≤ allowance) →
        (∀ (row : Fin caps.counts.count)
          (index : let hole := Fin.cast caps.counts.count_eq row
            Fin (saved.2.2.get hole).geometry.collar.count)
          (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
          OuterFanBudget attached.1.val (ordinary.cornerValues attached.1.val.assembly)
            (fun row face => selected.2.val.primitiveTables.get row face) row index fan allowance) →
        let tables := selected.2.val
        let values := closed.2.val.cornerValues
          (attached.1.val.family.cornerValues (ordinary.cornerValues attached.1.val.assembly)
            fun row face => tables.primitiveTables.get row face) diskValues
        bank.totalMismatch values < target ∧
          ∀ index, (contacts.entries.get index).contact.mismatch values ≤ allowance := by
  intro whole patch target positive bank pairing contacts originalBank allowance
    selected ordinary rimPaid fanPaid tables values
  have internalPaid : bank.totalMismatch values < target :=
    perimeter.prepareClosedCut_selectedFixedSlope_contactTotal_lt closed coordinates finite rim diskValues read
      depth ordered bank positive selected ordinary fanPaid
      (perimeter.prepareClosedCut_mixed_rim_paid closed coordinates finite (inverse := inverse) (models := models)
        ordinary (fun row face => tables.primitiveTables.get row face) diskValues rimPaid bank)
  have exposedPaid : ∀ index,
      (contacts.entries.get index).contact.mismatch values ≤ allowance :=
    perimeter.selectedFixedSlope_exposed_contact_mismatches_le closed coordinates patch.cut pairing contacts
      originalBank rim diskValues read (bank.perContactAllowance_positive positive) ordinary ordered
      selected rimPaid fanPaid
  exact ⟨internalPaid, exposedPaid⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
