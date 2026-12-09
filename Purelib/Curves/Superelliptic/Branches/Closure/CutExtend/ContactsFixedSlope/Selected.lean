module

import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection

/-! # Closed-cut contact allowance at the selected fixed-slope cap observation stage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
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
/-- The closed cut uses the observed cap stage paid at its original bank allowance.

The same held cap table supplies every finite corner and the certificate
for its cap–cap contacts. Mixed fan and mixed infinity contacts retain
their independent bounds on those exact finite and disk values.
-/
public theorem prepareClosedCut_selectedFixedSlope_contactTotal_lt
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
    let count := attached.1.val.family.attachment.triangles.length
    ∀ (bank : ContactBank whole.2.patch.assembly) {target : Rational} (_ : 0 < target),
      let allowance := bank.perContactAllowance target
      ∀ (selected : FixedSlopeContactSelection (frame := frame) caps rows depth allowance)
        (ordinary : Coordinates.OrdinaryCutPayment
          (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior allowance),
        let tables := selected.2.val
        let ordinaryValues := ordinary.cornerValues attached.1.val.assembly
        let capValues := tables.primitiveTables
        let finiteValues := attached.1.val.family.cornerValues ordinaryValues fun row face => capValues.get row face
        let values := closed.2.val.cornerValues finiteValues diskValues
        (∀ (row : Fin caps.counts.count)
          (index : let hole := Fin.cast caps.counts.count_eq row
            Fin (saved.2.2.get hole).geometry.collar.count)
          (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
          OuterFanBudget attached.1.val ordinaryValues (fun row face => capValues.get row face) row index fan
            allowance) →
        (∀ contact ∈ bank.entries,
          (contact.left.source.val < count ∧ count ≤ contact.right.source.val) ∨
            (contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
          contact.mismatch values ≤ allowance) →
        bank.totalMismatch values < target := by
  intro whole count bank target positive allowance selected ordinary tables ordinaryValues capValues finiteValues values
    mixedCap mixedDisk
  exact perimeter.prepareClosedCut_fixedSlope_contactTotal_lt closed coordinates finite rim diskValues read
    tables ordered bank positive ordinary selected.2.property mixedCap mixedDisk

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
