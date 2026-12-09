module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Native infinity rim at the entire clock of an original signed fine child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open SourceComponentSampling (BranchPayments)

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
  {depth extra : Nat} {fine : Refinement saved.meshes.cells depth} {fineExteriors : Exteriors fine}
  {intervals : List Subdivision.ParameterEdge}

/-- Read both rim channels from the same actual signed fine edge at any rational unit clock.

The selected subdivision takes the coarse clock of the signed child.
An existing scheduled clock retains its original owner, while a new
clock uses the original interior q producer. The same selected Point
and supplied fine sample then produce both affine name comparisons.
-/
public def prepareChildRim
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) extra sheet intervals)
    (retains : Retains saved.meshes.refined fine) (index : Fin word.edges.length) (clock : Subdivision.Endpoint)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor depth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) clock.parameter clock.inside) :
    let endpoint : Subdivision.Endpoint :=
      ⟨word.localParameter index clock.parameter, word.localParameter_inside index clock.inside⟩
    let childInside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 clock.inside
    (owner : ScheduledPoint payments endpoint) ×
      (point : {value : ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint //
        value = ScheduledPoint.point payments owner}) ×
        NamedEquivalent point.val.image.1.name
          (EdgeBank.Entry.Samples.input (inside := childInside) fineReadings).toApproximation.toNamed ×
        NamedEquivalent point.val.image.2.name
          (EdgeBank.Entry.Samples.value (inside := childInside) fineReadings).name :=
  let endpoint : Subdivision.Endpoint :=
    ⟨word.localParameter index clock.parameter, word.localParameter_inside index clock.inside⟩
  let owner : ScheduledPoint payments endpoint :=
    atScheduledClock curve products charts rows retained payments endpoint
  let point : ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint :=
    ScheduledPoint.point payments owner
  let compared := ComponentPoint.fineImageAgreement
    (saved := saved) (payment := saved.radius.payment) (source := source) (coordinates := coordinates)
    (sheet := sheet) (requested := requested) (endpoint := endpoint)
    (fineDepth := depth) (relativeDepth := extra) (fine := fine) (fineExteriors := fineExteriors)
    (intervals := intervals) point word retains index clock.parameter clock.inside rfl anchor
    fineCoordinates fineReadings
  ⟨owner, ⟨point, rfl⟩, compared⟩

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
