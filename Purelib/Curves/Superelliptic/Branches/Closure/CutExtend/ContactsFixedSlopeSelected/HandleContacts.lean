module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsFixedSlopeSelected.ContactTarget
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Pay both handle contact requests on the original selected closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Roots
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open BoundaryContactErrors (BoundaryContactRequest)
open BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison (FaceAreaRequest)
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
/-- The same local payments pay the internal and exposed handle contact requests.

The internal bank and exposed pairing belong to the original retained
polygon. The finite prefix and the rim read the same cap, ordinary, and
disk corners at the bank's shared allowance.
-/
public theorem selectedFixedSlope_closed_handleContacts_paid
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
    ∀ {magnitude sewingTarget wordTarget : Rational}
      (sewing : FaceAreaRequest patch.assembly magnitude sewingTarget)
      (word : BoundaryContactRequest patch.assembly wordTarget)
      (bank : ContactBank patch.assembly)
      {pairing : ProjectedEdgePairing patch.cut.vertexLabels patch.cut.boundary}
      (contacts : BoundaryContactBank patch.cut pairing)
      (originalBank : contacts = BoundaryContactBank.build patch.cut pairing),
      let target := min sewing.sewing.tolerance word.tolerance
      let allowance := bank.perContactAllowance target
      ∀ (selected : FixedSlopeContactSelection (frame := frame) caps rows depth allowance)
        (ordinary : Coordinates.OrdinaryCutPayment
          (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior allowance),
        let paid := perimeter.selectedFixedSlope_closed_contacts_paid (frame := frame)
          closed coordinates finite rim diskValues read (rows := rows) depth
          (retained := retained) (inverse := inverse) (models := models) ordered
          target (patch.relativeHandleContactAllowance bank sewing word).1
          bank (pairing := pairing) contacts originalBank selected ordinary
        let withLocalContacts {Rim Fan Result : Prop} (_ : Rim → Fan → Result) (goal : Prop) : Prop :=
          Rim → Fan → goal
        withLocalContacts paid (
          let tables := selected.2.val
          let values := closed.2.val.cornerValues
            (attached.1.val.family.cornerValues (ordinary.cornerValues attached.1.val.assembly)
              fun row face => tables.primitiveTables.get row face) diskValues
          bank.totalMismatch values ≤ target ∧
            ∀ index, (contacts.entries.get index).contact.mismatch values ≤ word.tolerance) := by
  intro whole patch magnitude sewingTarget wordTarget sewing word bank pairing contacts originalBank target allowance
    selected ordinary paid withLocalContacts rimPaid fanPaid tables values
  have paidBounds := paid rimPaid fanPaid
  exact patch.relativeHandleContacts_paid bank contacts values sewing word paidBounds.1 paidBounds.2

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
