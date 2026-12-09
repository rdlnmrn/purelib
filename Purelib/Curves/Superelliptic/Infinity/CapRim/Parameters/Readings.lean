module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Fan
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Original named parameter programs at an attached infinity rim address -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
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
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The decoded disk slot, its same physical seed and both paid endpoint programs.

The address names the original round and fine signed source. The programs
are indexed by the single selected reciprocal chart and supply eligible
readings at any requested native stage.
-/
@[expose] public def CappedRimParameters (retained : ReciprocalPreparation charts rows start)
    (perimeter : attached.Perimeter) (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length)
    (chart : Fin products.components.components.length) : Type :=
  let packet := perimeter.decomposition.components.get component
  (address : perimeter.FaceAddress packet position) ×
    (_seed : {seed : Fin sheets // seed = packet.2.get address.val.1}) × ChildRimParameters retained chart

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
