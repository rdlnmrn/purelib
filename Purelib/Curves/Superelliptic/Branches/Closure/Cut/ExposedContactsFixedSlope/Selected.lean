module

import Purelib.Curves.Superelliptic.Branches.Closure.Cut.ExposedContacts.FixedSlope
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.ContactsRim.Payment
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutPayment
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts

/-! # Exposed contacts from the literal selected cap table and native rim bounds -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Geometry.Rational (Box)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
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
/-- The original native rim bounds pay the exposed pairs on the selected fixed-slope cut.

The selected cap table supplies its own row payments. Both orders of a
mixed exposed contact read the original ordinary increment and disk
corners at the boundary contact bank's cyclic positions.
-/
public theorem selectedFixedSlope_exposed_contact_mismatches_le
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
    {depth : Nat}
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
    (selected : FixedSlopeContactSelection (frame := frame) caps rows depth allowance)
    (rimPaid : ∀ (component : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt component).length),
      let packet := perimeter.decomposition.components.get component
      let address := perimeter.componentSourceAt packet position
      let occurrence := attached.2.2.get address.val.2
      let host := componentOrdinaryHost (attached := attached) perimeter component position
      let corners := diskValues component (Fin.cast (closed.1.get component).word_length.symm position)
      let polynomial := (ordinary.2.2.atHost occurrence.face host).primitive.value
      let point := (fine.2.val.mesh occurrence.face).vertices.coordinate
      normSq ((corners 2 - corners 1) + (polynomial.eval (point host.edge.finish) -
        polynomial.eval (point host.edge.start))) ≤ allowance) :
    let ordinaryValues := ordinary.cornerValues attached.1.val.assembly
    let tables := selected.2.val
    let capValues := tables.primitiveTables
    let finiteValues := attached.1.val.family.cornerValues ordinaryValues fun row face => capValues.get row face
    let values := closed.2.val.cornerValues finiteValues diskValues
    (∀ (row : Fin caps.counts.count)
      (index : let hole := Fin.cast caps.counts.count_eq row
        Fin (saved.2.2.get hole).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq row)).interior + 1)),
      OuterFanBudget attached.1.val ordinaryValues (fun row face => capValues.get row face) row index fan
        allowance) →
    ∀ index, (bank.entries.get index).contact.mismatch values ≤ allowance := by
  intro ordinaryValues tables capValues finiteValues values mixedCap
  exact perimeter.fixedSlope_exposed_contact_mismatches_le closed coordinates patch pairing bank originalBank
    rim diskValues read tables positive ordinary ordered selected.2.property mixedCap
    (fun index mixed =>
      perimeter.mixed_rim_mismatch_le_of_cyclic closed coordinates (inverse := inverse) (models := models)
        ordinary (fun row face => capValues.get row face) diskValues rimPaid
        (bank.entries.get index).contact
        (originalBank.symm ▸ BoundaryContactBank.build_cyclic patch pairing index) mixed)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
