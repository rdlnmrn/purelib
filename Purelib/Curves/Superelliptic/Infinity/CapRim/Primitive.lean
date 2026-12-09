module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Parameters
public import Purelib.Curves.Superelliptic.Branches.Closure

/-! # Shared primitive readings on the original retained infinity disk -/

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

/-- Evaluate the common primitive on the original signed rim of an installed disk.

Each original rim position selects its own cached starting program. The
actual closed disk and that same indexed program bank feed the existing
shared model and the complete native face corner table.
-/
public def prepareCappedDiskPrimitives (actual : ComponentCoordinates products)
    (retained : ReciprocalPreparation actual rows start)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (diskIndex : Fin perimeter.decomposition.components.length)
    (chart : Fin products.components.components.length)
    (rim : (position : Fin (perimeter.componentWordAt diskIndex).length) →
      CappedRimParameters retained perimeter diskIndex position chart)
    (observationStage modelStage : Nat) :
    retained.DiskRimPreparation chart (closed.1.get diskIndex)
      (fun position => (rim position).2.2.2.1) observationStage modelStage :=
  prepareDiskFromRimStarts actual retained chart (closed.1.get diskIndex)
    (fun position => (rim position).2.2.2.1) observationStage modelStage

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
