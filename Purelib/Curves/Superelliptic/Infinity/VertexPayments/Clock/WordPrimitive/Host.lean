module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Host
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.EndpointWord.Interpolation
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Leaf domain of every scheduled point of the original attached interval -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace BoundaryGrid.SourceVertexPayments.ClockWord

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BoundaryGrid.SourceComponentSampling.BranchPayments retained saved.radius}
  {bank : BoundaryGrid.Fibres.ParameterBank saved requested}

variable {fineDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine}

variable {ordinaryCoordinates : Coordinates fine}
  {ordinaryPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources saved.meshes.cells
    ordinaryPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    ordinaryCoordinates sources current modelStart}

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line_zero line_one)
open Purelib.Polynomial.ClearSheetContinuation.Subdivision (Endpoint EndpointWord)

/-- The two original affine forms compute the same interpolated local clock. -/
private theorem interpolateClock_eq (left right clock : Rational) :
    (1 - clock) * left + clock * right = left + clock * (right - left) := by ring1

set_option cleanup.letToHave false in
/-- Every actual clock point of one attached native interval is inside its original host Model box.

The bounded original child identifies the clock interval. The complete
unit and signed word interpolation supplies the exact local clock at
the same bounded position, and the original host endpoints pay the
whole affine segment in the selected leaf and incoming sheet.
-/
public theorem host_ordinary_inside
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {relativeDepth depth : Nat} {intervals : List Subdivision.ParameterEdge}
    (native : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin native.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (native.edges.get nativeIndex))
    (ordered : sources.depth ≤ fineDepth) :
    let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq native.intervals_length)
    (endpoints : EndpointWord depth interval.left interval.right) →
    (unit : EndpointWord depth .first .last) →
    (word : ClockWord payments endpoints.val) →
    (vertex : Fin endpoints.val.length) →
    let cell := (saved.occurrences.get source).face
    let position := ordinaryCoordinates.hostPosition cell host
    let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
    domain.Contains (ordinaryAt payments word vertex) := by
  intro interval endpoints unit word vertex cell position domain
  let point := pointAt payments word vertex
  let clock := EndpointWord.localClock unit endpoints vertex
  have interpolated := EndpointWord.localClock_interpolate unit endpoints vertex
  have atClock : (endpoints.val.get vertex).parameter = native.localParameter nativeIndex clock.parameter :=
    (congrArg Endpoint.parameter interpolated).symm.trans
        ((interval.interpolate_parameter clock.parameter clock.inside).trans (interpolateClock_eq _ _ _))
  have pointRead := point.hostPoint_eq native nativeIndex clock.parameter atClock host
  have ends := LeafModels.host_ends_inside (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (refined := fine) (coordinates := ordinaryCoordinates) (sources := sources) models ordered cell host
  exact (congrArg domain.Contains pointRead).mpr (Box.contains_line ends.1 ends.2 clock.inside)

set_option cleanup.letToHave false in
/-- Read the original host start and finish at the actual scheduled word endpoints.

The complete signed host and original bounded interval fix the endpoint
order. The two scalar readbacks use the same Point caches as the whole
word's primitive sum.
-/
public theorem host_ordinary_ends
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {relativeDepth depth : Nat} {intervals : List Subdivision.ParameterEdge}
    (native : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin native.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (native.edges.get nativeIndex)) :
    let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq native.intervals_length)
    (endpoints : EndpointWord depth interval.left interval.right) →
    (word : ClockWord payments endpoints.val) →
    let coordinate := (fine.mesh (saved.occurrences.get source).face).vertices.coordinate
    ordinaryAt payments word endpoints.first = coordinate host.edge.start ∧
      ordinaryAt payments word endpoints.last = coordinate host.edge.finish := by
  intro interval endpoints word coordinate
  have firstClock : native.localParameter nativeIndex 0 = interval.left.parameter := by
    change interval.left.parameter + 0 * (interval.right.parameter - interval.left.parameter) =
      interval.left.parameter
    ring1
  have lastClock : native.localParameter nativeIndex 1 = interval.right.parameter := by
    change interval.left.parameter + 1 * (interval.right.parameter - interval.left.parameter) =
      interval.right.parameter
    ring1
  have firstRead : (endpoints.val.get endpoints.first).parameter = native.localParameter nativeIndex 0 :=
    (congrArg Endpoint.parameter endpoints.get_first).trans firstClock.symm
  have lastRead : (endpoints.val.get endpoints.last).parameter = native.localParameter nativeIndex 1 :=
    (congrArg Endpoint.parameter endpoints.get_last).trans lastClock.symm
  let first := pointAt payments word endpoints.first
  let last := pointAt payments word endpoints.last
  let start := coordinate host.edge.start
  let finish := coordinate host.edge.finish
  exact ⟨(first.hostPoint_eq native nativeIndex 0 firstRead host).trans (line_zero start (finish - start)),
    (last.hostPoint_eq native nativeIndex 1 lastRead host).trans (line_one start finish)⟩

set_option cleanup.letToHave false in
/-- Read the ordinary primitive increment of the actual clock word on its directed host side. -/
public theorem host_ordinary_increment_eq
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    {relativeDepth depth : Nat} {intervals : List Subdivision.ParameterEdge}
    (native : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (nativeIndex : Fin native.edges.length)
    (host : LiftedWord.HostEntry (fine.mesh (saved.occurrences.get source).face) (native.edges.get nativeIndex))
    (primitive : CoefficientPolynomial) :
    let interval := intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq native.intervals_length)
    (endpoints : EndpointWord depth interval.left interval.right) →
    (word : ClockWord payments endpoints.val) →
    let coordinate := (fine.mesh (saved.occurrences.get source).face).vertices.coordinate
    primitive.eval (ordinaryAt payments word endpoints.last) -
      primitive.eval (ordinaryAt payments word endpoints.first) =
        primitive.eval (coordinate host.edge.finish) - primitive.eval (coordinate host.edge.start) := by
  intro interval endpoints word coordinate
  have readings : ordinaryAt payments word endpoints.first = coordinate host.edge.start ∧
      ordinaryAt payments word endpoints.last = coordinate host.edge.finish :=
    host_ordinary_ends payments native nativeIndex host endpoints word
  exact congrArg₂ (fun finish start : Canonical => primitive.eval finish - primitive.eval start) readings.2 readings.1

end BoundaryGrid.SourceVertexPayments.ClockWord
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
