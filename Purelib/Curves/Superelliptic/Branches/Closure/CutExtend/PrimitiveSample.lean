module

public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ContactAccounting
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Polygon.Stokes

/-! # Primitive sample accounting on the actual closed cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (ContactBank)
open SewnPrimitiveRequests (Request)
open SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle edgeListArea)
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

/-- A paid closed contact total certifies the face errors and exact Stokes reading of the same sample.

The sample is indexed by the original prepared polygon and both original
corner banks. Its Stokes identity uses its retained boundary area.
-/
public theorem prepareClosedCut_sample_accounting
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (diskValues : (component : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get component).1.length → PrimitiveValues 3) :
    let whole := perimeter.prepareClosedCut closed coordinates finite
    let values := closed.2.val.cornerValues finiteValues diskValues
    ∀ (bank : ContactBank whole.2.patch.assembly) (sample : CachedSample whole.2.patch values)
      {target : Rational} (request : Request whole.2.patch.assembly target),
      bank.totalMismatch values ≤ request.tolerance →
      sample.faces.squaredErrors < target ∧
        edgeListArea sample.energyValues (whole.2.patch.cut.triangles.flatMap OrientedTriangle.boundary) =
          sample.boundaryArea := by
  intro whole values bank sample target request paid
  exact ⟨sample.accurate_of_contactTotal bank request paid, sample.surface_eq_boundary⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
