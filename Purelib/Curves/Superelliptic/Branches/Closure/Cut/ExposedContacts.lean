module

public import Purelib.Curves.Superelliptic.Branches.Closure.Cut.Pairing
import Purelib.Topology.Surface.DiskClosure.ExposedContacts
public import Purelib.Topology.Surface.DiskClosure.Extend.Contacts
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.DirectedBoundary
import Purelib.Curves.Superelliptic.Branches.Attachment.DirectedSides.Complete

/-! # Source comparisons on the exposed pairs of the original closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure (finiteContactPreimage exposed_mismatches_le)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open SewnPrimitiveContacts
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The original exposed cut pairs pay from their finite and mixed chart comparisons.

The supplied bank retains the original ordered cut pair occurrences.
The finite decoder reads the same capped faces. When both sides belong
to an infinity disk, the original rim forces one disk to read both.
-/
public theorem exposed_contact_mismatches_le
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : fine.2.val.Coordinates)
    {indices : List (Fin closed.2.val.attachment.triangles.length)}
    {boundary : List
      (OrientedEdge (fineRealized.vertices.count + caps.counts.total + perimeter.decomposition.components.length))}
    (patch : CutPatch closed.2.val.attachment.indexed.triangulation.faces indices boundary)
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (bank : BoundaryContactBank patch pairing)
    (originalBank : bank = BoundaryContactBank.build patch pairing)
    (rim : (row : Fin perimeter.decomposition.components.length) →
      Data.Vector Canonical (perimeter.componentWordAt row).length)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    {allowance : Rational} (nonnegative : 0 ≤ allowance) :
    let count := attached.1.val.family.attachment.triangles.length
    let values := closed.2.val.cornerValues finiteValues diskValues
    (∀ index : Fin pairing.pairs.length,
      let contact := (bank.entries.get index).contact
      ∀ (left : contact.left.source.val < count) (right : contact.right.source.val < count),
        (finiteContactPreimage closed contact left right).mismatch finiteValues ≤ allowance) →
    (∀ index : Fin pairing.pairs.length,
      let contact := (bank.entries.get index).contact
      (contact.left.source.val < count ∧ count ≤ contact.right.source.val) ∨
        (contact.right.source.val < count ∧ count ≤ contact.left.source.val) →
      contact.mismatch values ≤ allowance) →
    ∀ index, (bank.entries.get index).contact.mismatch values ≤ allowance := by
  intro count values finitePaid mixedPaid
  have unique := Caps.edgeOccurrences_nodup attached.1.val coordinates
  exact exposed_mismatches_le closed patch pairing bank originalBank
    perimeter.componentWordAt_reordering (attached.frame_reverse_absent unique) perimeter.componentWordAt_cyclic
    perimeter.componentWordAt_start_injective rim finiteValues diskValues read nonnegative finitePaid mixedPaid

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
