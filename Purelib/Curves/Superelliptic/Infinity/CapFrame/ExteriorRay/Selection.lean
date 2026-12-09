module

public import Purelib.Curves.Superelliptic.Infinity.CapFrame.ExteriorRay.Retag
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection.ExteriorRay
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The original exterior ray on its paid fine source owner -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {collars : Collars (domains := domains) realized collarStart collarRequest}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- Transport one already located capped ray and its exact original seed position. -/
private def retagLocatedExteriorSeed
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (perimeter : attached.Perimeter) (seed : Fin sheets) {query : Canonical}
    (hit : (ray : attached.2.2.ExteriorRay query) ×
      (sheet : Fin sheets) × {located : perimeter.SourcePosition ray.2.1 sheet //
        perimeter.decomposition.read located.val = seed ∧
          (perimeter.incoming.values ray.2.1).forward seed = sheet}) :
    RefinedRaySource ⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ fine.1 query seed :=
  let original := exteriorRayOfAttachment domains fine fineRealized attached perimeter
    ⟨hit.2.2.val.val, hit.2.2.property.1⟩ hit.1
  retagExteriorRay same.symm fine.1 query original

/-- Transport the actual signed capped ray and saved seed position to their paid frame.

The physical ray locator is used once on the actual capped occurrence
table. The owner identity transports that exact hit and its stored fine
inputs to the frame used by the original affine ray program.
-/
public def cappedExteriorRaySource
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (same :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (perimeter : attached.Perimeter) (positions : perimeter.decomposition.Positions)
    (seed : Fin sheets) (query : Canonical) (outside : ¬ domains.val.bank.ambient.StrictContains query) :
    RefinedRaySource ⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ fine.1 query seed :=
  retagLocatedExteriorSeed grid same perimeter seed (perimeter.locateExteriorSeed positions seed query outside)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
