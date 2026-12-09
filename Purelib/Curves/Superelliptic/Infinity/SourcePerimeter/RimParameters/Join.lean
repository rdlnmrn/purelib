module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing.Parameters
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing.Images
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Original named parameter joins in the materialized spatial child words -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Fin (Bijection)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- Within the same signed paid source, consecutive spatial children share one literal parameter program. -/
public theorem childRimParameters_adjacent (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (before after : Fin intervals.length) (step : before.val + 1 = after.val) :
    (childRimParameters payments seed source bounded intervals intervalsRead before).2.2.val =
      (childRimParameters payments seed source bounded intervals intervalsRead after).2.1.val := by
  let word := (atIncoming payments payments.incoming seed source).values
  let additional := PaidVertices.depth saved.radius payments.branch word - spatialDepth
  let depthRead := atIncoming_spatialDepth payments seed source bounded
  have original := PaidVertices.endpointParameter_adjacent saved.radius payments.branch word intervals intervalsRead
    additional depthRead before after step
  have left := childRimParameters_programs payments seed source bounded intervals intervalsRead before
  have right := childRimParameters_programs payments seed source bounded intervals intervalsRead after
  exact left.2.trans (original.symm.trans right.1.symm)

/-- The final paid child and first child of the following original signed source have equivalent parameters.

The two source owners use their separately retained clocks on the same
original return orbit. The affine seam comparison covers the final
stored source and the last-to-first return.
-/
public def childRimParameters_orbitJoin (payments : SourcePayments saved initial requested)
    {base : Fin sheets} (orbit : (FrameSources.Prefixes.returned payments.coarse).Orbit base)
    (round : Fin orbit.labels.length) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (before after : Fin intervals.length)
    (final : before.val + 1 = intervals.length) (first : after.val = 0) :
    let next := orbitSuccessor payments orbit round source
    let left := childRimParameters payments (orbit.get round) source bounded intervals intervalsRead before
    let right := childRimParameters payments (orbit.get next.1) next.2 bounded intervals intervalsRead after
    Equivalent left.2.2.val.toApproximation right.2.1.val.toApproximation := by
  let next := orbitSuccessor payments orbit round source
  let leftWord := (atIncoming payments payments.incoming (orbit.get round) source).values
  let rightWord := (atIncoming payments payments.incoming (orbit.get next.1) next.2).values
  let leftAdditional := PaidVertices.depth saved.radius payments.branch leftWord - spatialDepth
  let rightAdditional := PaidVertices.depth saved.radius payments.branch rightWord - spatialDepth
  let leftDepth := atIncoming_spatialDepth payments (orbit.get round) source bounded
  let rightDepth := atIncoming_spatialDepth payments (orbit.get next.1) next.2 bounded
  have leftRead := (childRimParameters_programs payments (orbit.get round) source
    bounded intervals intervalsRead before).2
  have rightRead := (childRimParameters_programs payments (orbit.get next.1) next.2
    bounded intervals intervalsRead after).1
  have lastTarget := PaidVertices.rightEndpoint_terminalParameter saved.radius payments.branch leftWord
    intervals intervalsRead leftAdditional leftDepth before final
  have firstPoint := PaidVertices.leftEndpoint_initialParameter saved.radius payments.branch rightWord
    intervals intervalsRead rightAdditional rightDepth after first
  exact Eq.mpr (congrArg₂ (fun left right : GeometricApproximation =>
    Equivalent left.toApproximation right.toApproximation)
    (leftRead.trans lastTarget) (rightRead.trans firstPoint))
    (orbit_terminal_successor_parameters payments orbit round source)

/-- Use the same original return orbit after transporting its exact retained return map.

The next paid source can be addressed by its original fine round and
coarse row. On the last coarse row, the same cyclic round successor
supplies the first source and preserves the final return.
-/
public def childRimParameters_returnJoin (payments : SourcePayments saved initial requested)
    {returned : Bijection sheets sheets} (same : returned = FrameSources.Prefixes.returned payments.coarse)
    {base : Fin sheets} (orbit : returned.Orbit base)
    (round nextRound : Fin orbit.labels.length) (source nextSource : Fin saved.sources.positions.length)
    (step :
      if later : source.val + 1 < saved.sources.positions.length then
        nextRound = round ∧ nextSource = ⟨source.val + 1, later⟩
      else nextRound = cyclicSuccessor orbit.labels_positive round ∧ nextSource.val = 0)
    {spatialDepth : Nat} (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (before after : Fin intervals.length)
    (final : before.val + 1 = intervals.length) (first : after.val = 0) :
    let left := childRimParameters payments (orbit.get round) source bounded intervals intervalsRead before
    let right := childRimParameters payments (orbit.get nextRound) nextSource bounded intervals intervalsRead after
    Equivalent left.2.2.val.toApproximation right.2.1.val.toApproximation := by
  subst returned
  have read : orbitSuccessor payments orbit round source = (nextRound, nextSource) := by
    unfold orbitSuccessor
    by_cases later : source.val + 1 < saved.sources.positions.length
    · rw [dite_eq_left later]
      rw [dite_eq_left later] at step
      have exactStep := step
      exact (Prod.ext exactStep.1 exactStep.2).symm
    · rw [dite_eq_right later]
      rw [dite_eq_right later] at step
      have exactStep := step
      exact (Prod.ext exactStep.1 (Fin.ext exactStep.2)).symm
  let left := childRimParameters payments (orbit.get round) source bounded intervals intervalsRead before
  let claim (position : Fin orbit.labels.length × Fin saved.sources.positions.length) : Type :=
    let right := childRimParameters payments (orbit.get position.1) position.2 bounded intervals intervalsRead after
    Equivalent left.2.2.val.toApproximation right.2.1.val.toApproximation
  exact Eq.mp (congrArg claim read)
    (childRimParameters_orbitJoin payments orbit round source bounded intervals intervalsRead before after final first)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
