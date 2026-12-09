module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing.Images
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Comparison
import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # The original rim parameter at the joins of a retained perimeter orbit -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}

namespace SourcePayments

open ComponentSampling (PaidVertices)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)

variable {initial requested : Nat}

/-- Compare the saved terminal parameter with the next original incoming program of the same paid orbit.

Both actual signed image channels meet at the same ordinary vertex.
The chart key comes from the original paid return orbit and the same
paired image comparison supplies equivalence at independent stages,
including the last-to-first return.
-/
public def orbit_terminal_successor_parameters (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) :
    let next := orbitSuccessor payments orbit round source
    let ending := (atIncoming payments payments.incoming (orbit.get round) source).values
    let terminal := PaidVertices.targetPoint saved.radius payments.branch ending
      (PaidVertices.terminalTargetIndex saved.radius payments.branch ending)
    let beginning := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values.endpoints.val.1
    Equivalent terminal.boundaryParameter.toApproximation beginning.boundaryParameter.toApproximation := by
  let next := orbitSuccessor payments orbit round source
  let ending := (atIncoming payments payments.incoming (orbit.get round) source).values
  let endIndex := PaidVertices.terminalTargetIndex saved.radius payments.branch ending
  let terminal := PaidVertices.targetPoint saved.radius payments.branch ending endIndex
  let beginning := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values.endpoints.val.1
  let original := orbit_terminal_successor_images payments orbit round source
  have terminalChart : terminal.component = (anchorPosition payments base).1 :=
    (PaidVertices.targetPoint_component saved.radius payments.branch ending endIndex).trans
      ((source_component payments (orbit.get round) source).trans (orbit_component_get payments orbit round))
  have beginningChart : beginning.component = (anchorPosition payments base).1 :=
    (source_component payments (orbit.get next.1) next.2).trans (orbit_component_get payments orbit next.1)
  exact terminal.boundaryParametersEquivalent beginning terminalChart beginningChart original.1 original.2

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
