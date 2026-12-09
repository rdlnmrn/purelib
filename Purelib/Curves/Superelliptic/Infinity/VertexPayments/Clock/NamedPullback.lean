module

public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Value

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NamedPullback
public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings.Apart

/-! # A common coefficient chart for every clock of the original signed source -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments.ScheduledPoint

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt (UniformPayment)
open SourceComponentSampling (BranchPayments)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}

/-- The signed clock uses its original anchor's one fixed unit floor and the same cleared-cell ordinary floor.

The cached clock owner supplies the selected Point and both actual
sample programs. Its retained component equation transports only the
unit floor’s component index. The original weighted rows then compare
at this same clock without another root or point preparation.
-/
public def namedCoefficient_affine
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {endpoint : Subdivision.Endpoint} (owner : ScheduledPoint payments endpoint) {floor : Nat}
    (ordinaryFloor : UniformPayment (saved.meshes.faces.regularAt (saved.occurrences.get source).face).clearance floor)
    (unitFloor : ValuePreparation (charts.coordinates payments.values.endpoints.val.1.component)) :=
  let selected := point payments owner
  let componentRead := selected.position_component.trans (component_eq_anchor payments owner)
  let floorAtPoint : ValuePreparation (charts.coordinates selected.position.val.1) :=
    Eq.mpr (congrArg (fun component => ValuePreparation (charts.coordinates component)) componentRead) unitFloor
  selected.namedCoefficient_affine (fun index => Coherence.exact (coefficients index))
    floorAtPoint (selected.ordinaryApartTail ordinaryFloor)

end BoundaryGrid.SourceVertexPayments.ScheduledPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
