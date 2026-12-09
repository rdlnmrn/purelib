module

import Purelib.Curves.Superelliptic.Branches.Closure.Primitive.BranchPathModel
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.PathModel.Restaging

/-! # The coherent branch path reads its signed source in the closed corner family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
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
/-- Every stage reads the original signed cap increment in the actual closed corner assembly.

The two original attachment decoders select the same retained cap row
and ordered side. The program reads that row's actual model and observation
clocks, independently of the ordinary and disk corner families.
-/
public theorem closedBranchSource_refinement_integral
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    (branches : (stage : Nat) → caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (modelStage observation : Nat → Nat)
    (ordinary : Nat → Fin attached.1.val.assembly.count → PrimitiveValues 3)
    (disks : Nat → (disk : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get disk).1.length → PrimitiveValues 3)
    (edge : SourceEdge closed.2.val.attachment.triangles.length)
    (finiteEdge : SourceEdge attached.1.val.family.attachment.triangles.length)
    (row : Fin caps.counts.count) (native : SourceEdge (rowTriangles fineRealized caps row).length)
    (original : (FamilyPreparation.readSource closed.2.val edge).val = .inl finiteEdge)
    (decoded : (FamilyPreparation.readSource attached.1.val.family finiteEdge).val = .inr ⟨row, native⟩)
    (program : PrimitiveCornerTables.SourceRefinementAt caps branches cornerBanks modelStage observation row native)
    (index : Nat) :
    let finite := attached.1.val.family
    let samples := caps.preparePrimitiveCornerTablesAt (branches (modelStage index)) cornerBanks (observation index)
    let finiteValues := FamilyPreparation.cornerValues finite (ordinary index) fun row face => samples.get row face
    let values := FamilyPreparation.cornerValues closed.2.val finiteValues (disks index)
    (program.val.model index).integralSample = edge.increment values := by
  intros finite samples finiteValues values
  exact (congrArg PathModel.integralSample (program.property index).1).trans
    (perimeter.closedBranchSource_pathIntegral closed (branches (modelStage index)) cornerBanks (observation index)
      (ordinary index) (disks index) edge finiteEdge row native original decoded)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
