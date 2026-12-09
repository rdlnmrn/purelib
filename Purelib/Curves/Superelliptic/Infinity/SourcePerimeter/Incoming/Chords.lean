module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Preparation
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming

/-! # Native endpoint comparisons on the retained original incoming sheet -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace SourcePayments

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- Read the native comparisons for the same paid word selected by the original incoming action.

The source position and actual local sheet select an already stored
comparison packet. No signed point word or native movement is searched
for or prepared again.
-/
public def atIncomingChords (held : SourcePayments.WithChords saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) :
    ComponentSampling.PaidVertices.NativeChords saved.radius held.1.branch
      (atIncoming held.1 held.1.incoming seed source).values :=
  let physical := (FrameSources.Incoming.values held.1.incoming source).forward seed
  (held.2.get source).get physical

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
