module

public import Purelib.Curves.Superelliptic.Infinity.Orbit
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling.PaidVertices (targets targetPoint targetPoint_component)

namespace SourcePayments

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Every actual paid point along a directed retained return packet belongs to its original infinity component.

The selected orbit member supplies its actual initial sheet. The
original incoming action then selects the paid word at the bounded
signed source, and the bounded target reads that word's original Point
and selected chart images.
-/
public theorem orbit_target_component (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (BoundaryPreparation.FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length)
    (index : Fin (targets saved.radius payments.branch
      (atIncoming payments payments.incoming (orbit.get round) source).values).length) :
    (targetPoint saved.radius payments.branch
      (atIncoming payments payments.incoming (orbit.get round) source).values index).component =
      (anchorPosition payments base).1 := by
  let sheet := orbit.get round
  let actual := atIncoming payments payments.incoming sheet source
  exact (targetPoint_component saved.radius payments.branch actual.values index).trans
    ((source_component payments sheet source).trans (orbit_component_get payments orbit round))

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
