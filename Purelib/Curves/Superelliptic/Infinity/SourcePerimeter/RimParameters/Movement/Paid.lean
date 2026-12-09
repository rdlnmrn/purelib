module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Movement.Native
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints.Movement.Reserve

/-! # The paid native movement of an original chart child at its original two clocks -/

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
open ComponentSampling (PaidVertices)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open ComponentPoint.NativeSteps.Chords (movementRate)
open Purelib.Data.Rat.Fraction (Rational)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace SourcePayments

universe u

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- The materialized source movement pays the native chart program gap of each original spatial child. -/
@[expose] public def ChildRimMovementBound : Prop :=
  ∀ (payments : SourcePayments.{u} saved initial requested) (reserve : Rational) (_positive : 0 < reserve)
    (bank : NativeMovementBank payments reserve) (stage : Nat) (_later : bank.stage ≤ stage)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length),
    let result := childRimParameters payments seed source bounded intervals intervalsRead child
    let edge := intervals.get child
    coordinateLength (result.2.1.val.sample stage - result.2.2.val.sample stage) <
      2 * (movementRate saved source * (edge.right.parameter - edge.left.parameter)) + reserve

set_option cleanup.letToHave false in
/-- Both native chart programs use the same original signed word and the original child movement. -/
public theorem childRimMovement_lt : ChildRimMovementBound.{u} (saved := saved)
    (initial := initial) (requested := requested) := by
  intro payments reserve positive bank stage later seed source spatialDepth bounded intervals intervalsRead child
    result edge
  let actual := (atIncoming payments payments.incoming seed source).values
  let additional := PaidVertices.depth saved.radius payments.branch actual - spatialDepth
  let depthRead := atIncoming_spatialDepth payments seed source bounded
  let held := (bank.get source).get seed
  have covered := (bank.source_le_stage source seed).trans later
  have paid := PaidVertices.childMovement_lt_reserve saved.radius payments.branch actual
    intervals intervalsRead additional depthRead reserve positive held stage covered child
  have read := childRimParameters_programs payments seed source bounded intervals intervalsRead child
  have move := congrArg₂ (fun first last : GeometricApproximation =>
    coordinateLength (first.sample stage - last.sample stage)) read.1 read.2
  exact move.trans_lt paid

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
