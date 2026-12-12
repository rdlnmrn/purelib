module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts.Attached
import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCap.FixedSlope

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.ExposedContacts
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.Contacts.FixedSlope
import Purelib.Topology.Surface.DiskClosure.Extend.Contacts

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Exposed closed-cut payments for the original fixed-slope cap tables -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Roots
open Purelib.Geometry.Rational (Box)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure (finiteContactPreimage)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open SewnPrimitiveContacts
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
/-- Pay every actual exposed pair using the original finite and disk corner values.

The finite preimage of each exposed pair inherits the consecutive
corner order from the original pair constructor. The ordinary and
fixed-slope cap proofs pay that same preimage.
-/
public theorem fixedSlope_exposed_contact_mismatches_le
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List
      (OrientedEdge (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length))}
    (patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary)
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (bank : BoundaryContactBank patch pairing)
    (originalBank : bank = BoundaryContactBank.build patch pairing)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {sampleStage depth : Nat} (tables : FixedSlopeTables frame caps rows sampleStage depth)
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
    {allowance : Rational} (positive : 0 < allowance)
    (ordinary : Coordinates.OrdinaryCutPayment
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models internal exterior allowance)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    (outer : ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole allowance) :
    let count := attached.1.val.family.attachment.triangles.length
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
    (∀ index : Fin pairing.pairs.length,
      let contact := (bank.entries.get index).contact
      (contact.left.source.val < count ∧ count ≤ contact.right.source.val) ∨
        (contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
      contact.mismatch values ≤ allowance) →
    ∀ index, (bank.entries.get index).contact.mismatch values ≤ allowance := by
  intro count ordinaryValues capValues finiteValues values mixedCap mixedDisk
  have finitePaid (index : Fin pairing.pairs.length) :
      let contact := (bank.entries.get index).contact
      ∀ (left : contact.left.source.val < count) (right : contact.right.source.val < count),
        (closed.finiteContactPreimage contact left right).mismatch finiteValues ≤ allowance := by
    intro contact left right
    have order := originalBank.symm ▸ BoundaryContactBank.build_cyclic patch pairing index
    let native := closed.finiteContactPreimage contact left right
    have nativeOrder := closed.finiteContactPreimage_cyclic contact left right order.1 order.2
    exact PrimitiveCornerTables.attached_contact_mismatch_le_of_rows attached.1.val ordinary capValues ordered
      positive mixedCap native nativeOrder (fun onCapLeft onCapRight =>
        tables.attached_cap_contact_mismatch_le attached.1.val ordinaryValues positive outer
          native onCapLeft onCapRight nativeOrder)
  exact perimeter.exposed_contact_mismatches_le closed coordinates patch pairing bank originalBank
    rim finiteValues diskValues read positive.le finitePaid mixedDisk

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
