module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Data.Vector.Basic

/-! # The retained original installed disks as closed contact inputs -/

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

/-- Read the original native disk corners at their exact retained rim samples. -/
public theorem savedDiskContactRead {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (programs : (disk : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt disk).length → ChartParameter retained (chart disk))
    (observationStage modelStage : Nat)
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage)) :
    let rim (row : Fin perimeter.decomposition.components.length) :
        Purelib.Data.Vector Canonical (perimeter.componentWordAt row).length :=
      vectorOfFn fun index =>
        (saved.get row).2.2.1.2.val (Fin.cast (closed.1.get row).word_length.symm index)
    let diskValues (row : Fin perimeter.decomposition.components.length)
        (face : Fin (closed.1.get row).1.length) := (saved.get row).2.2.2.val face
    ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face := by
  intro rim diskValues row face
  exact (saved.get row).2.face_eq_cornerValues face

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
