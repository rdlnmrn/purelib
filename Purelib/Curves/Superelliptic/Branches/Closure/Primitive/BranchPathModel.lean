module

public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.PathModel
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

/-! # The original branch-chart model on a decoded signed closed source -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge)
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
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The actual branch source model integrates that occurrence's closed corner-table increment.

The two saved attachment decoders keep the original native row, face and
ordered corners. The installed branch stage and its paid corner observation
supply the same model and the same original local primitive values.
-/
public theorem closedBranchSource_pathIntegral (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {branchStage : Nat} (branches : caps.BranchPrimitives rows branchStage) (cornerBanks : caps.CornerBanks)
    (observation : Nat)
    (ordinary : Fin attached.1.val.assembly.count → PrimitiveValues 3)
    (disks : (disk : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get disk).1.length → PrimitiveValues 3)
    (edge : SourceEdge closed.2.val.attachment.triangles.length)
    (finiteEdge : SourceEdge attached.1.val.family.attachment.triangles.length)
    (row : Fin caps.counts.count) (native : SourceEdge (rowTriangles fineRealized caps row).length)
    (original : (FamilyPreparation.readSource closed.2.val edge).val = .inl finiteEdge)
    (decoded : (FamilyPreparation.readSource attached.1.val.family finiteEdge).val = .inr ⟨row, native⟩) :
    let finite := attached.1.val.family
    let samples := caps.preparePrimitiveCornerTablesAt branches cornerBanks observation
    let capValues := fun row face => samples.get row face
    let finiteValues := FamilyPreparation.cornerValues finite ordinary capValues
    let values := FamilyPreparation.cornerValues closed.2.val finiteValues disks
    (PrimitiveCornerTables.sourcePathModelAt caps branches cornerBanks observation row native).integralSample =
      edge.increment values := by
  intros finite samples capValues finiteValues values
  have outer := FamilyPreparation.readSource_increment closed.2.val finiteValues disks edge
  have inner := FamilyPreparation.readSource_increment finite ordinary capValues finiteEdge
  rw [original] at outer
  rw [decoded] at inner
  exact (PrimitiveCornerTables.sourcePathModelAt_integral caps branches cornerBanks observation row native).trans
    (inner.symm.trans outer.symm)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
