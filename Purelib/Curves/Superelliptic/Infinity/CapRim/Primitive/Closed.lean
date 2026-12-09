module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend.Contacts.Primitive
public import Purelib.Curves.Superelliptic.Branches.Closure.CutExtend
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Data.Vector.Basic

/-! # Exact cancellation on the actual closed cut using the saved disk primitive bank -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact sourceContacts)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {start : Nat}
  {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The prepared infinity bank has zero mismatch at every appended-only contact of the actual closed cut.

The contact uses the original two signed face occurrences. Their common
disk reads from the same stored center and rim table at the requested
model and observation stages.
-/
public theorem cappedDiskPrimitiveBank_appended_mismatch_zero {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure) (coordinates : Coordinates fine.2.val)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon finiteForest)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (programs : (disk : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt disk).length → ChartParameter retained (chart disk))
    (observationStage modelStage : Nat)
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (finiteValues : Fin attached.1.val.family.attachment.triangles.length → PrimitiveValues 3)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts (perimeter.prepareClosedCut closed coordinates finite).2.patch.assembly)
    (left : attached.1.val.family.attachment.triangles.length ≤ contact.left.source.val)
    (right : attached.1.val.family.attachment.triangles.length ≤ contact.right.source.val) :
    contact.mismatch (closed.2.val.cornerValues finiteValues (fun row face => (saved.get row).2.2.2.val face)) = 0 := by
  let rim (row : Fin perimeter.decomposition.components.length) :
      Purelib.Data.Vector Canonical (perimeter.componentWordAt row).length :=
    vectorOfFn fun index =>
      (saved.get row).2.2.1.2.val (Fin.cast (closed.1.get row).word_length.symm index)
  let values (row : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get row).1.length) :=
    (saved.get row).2.2.2.val face
  have read (row : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get row).1.length) :
      values row face = Disk.cornerValues (closed.1.get row) (rim row) face :=
    (saved.get row).2.face_eq_cornerValues face
  exact perimeter.prepareClosedCut_appendedContact_mismatch_zero closed coordinates finite
    rim finiteValues values read contact member left right

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
