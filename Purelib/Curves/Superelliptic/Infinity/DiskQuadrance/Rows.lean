module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance.Reserve
public import Purelib.Curves.Superelliptic.Branches.Closure
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices.Rim

/-! # Quadratic energy on the original oriented installed disk row -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open ComponentPoint (ChartParameter)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation


variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The same installed oriented disk pays its quadratic signed row charge.

The original perimeter supplies the cyclic join and injective start
labels. All geometry and primitive values stay with the supplied
prepared disk from the actual closure.
-/
@[expose] public def InstalledDiskQuadranceRowPaid : Prop :=
  ∀ (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (row : Fin perimeter.decomposition.components.length)
    (chart : Fin products.components.components.length)
    (rim : Fin (perimeter.componentWordAt row).length → ChartParameter retained chart)
    (observationStage modelStage : Nat)
    (saved : retained.DiskRimPreparation chart (closed.1.get row) rim observationStage modelStage)
    (_oriented : ∀ face : Fin (closed.1.get row).1.length,
      0 ≤ coordinateTriangleArea (saved.cornerPoint face 0) (saved.cornerPoint face 1) (saved.cornerPoint face 2)),
    -saved.quadranceEnergyLoss ≤ saved.signedEnergy

set_option cleanup.letToHave false in
/-- The actual original cyclic and unique rim starts supply the quadratic signed lower bound. -/
public theorem installedDisk_signedEnergy_lower_of_quadrance :
    InstalledDiskQuadranceRowPaid (retained := retained) (attached := attached) := by
  intro perimeter closed row chart rim observationStage modelStage saved oriented
  let word := perimeter.componentWordAt row
  let chosen := closed.1.get row
  have ordered (index : Fin word.length) := perimeter.componentWordAt_cyclic row index
  have unique : Function.Injective (fun index : Fin word.length => (word.get index).start) :=
    perimeter.componentWordAt_start_injective row
  exact DiskRimPreparation.signedEnergy_lower_of_quadranceEnergyLoss (retained := retained)
    (chart := chart) (disk := chosen) (rim := rim) (observationStage := observationStage)
    (modelStage := modelStage) saved ordered unique oriented

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
