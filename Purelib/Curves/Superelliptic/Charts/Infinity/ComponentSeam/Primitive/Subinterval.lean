module

public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam.Primitive
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.PrimitiveChord
public import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # A finite signed subinterval of the original ordinary host and installed disk model -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedPullbackError signed_pullback_pair_error_le)
open Purelib.Curves.Superelliptic.Charts.Infinity (RootProducts)
open RootProducts (ComponentCoordinates)
open ComponentCoordinates (ReciprocalPreparation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)

open PuncturedFaces.CellMeshes
open Refinement
open Coordinates

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {curve : Curve degree.value} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}
  {reciprocalStart ordinaryStage modelStage observationStage : Nat}
  {verticesCount componentCount : Nat} {diskIndex : Fin componentCount}
  {word : List (OrientedEdge verticesCount)}

set_option cleanup.letToHave false in
/-- Pay the opposing primitive increments from the same original host and installed disk model.

The two signed Points carry their original q samples and ordinary coordinates.
Their physical reads place both coordinates on the supplied native host at
its own bounded local clocks. The original host domain and component
model pay the inverse-power chord with independent endpoint error scales.
The measured coefficient difference is retained at the original stop.
-/
public theorem DiskRimPreparation.signedSubintervalIncrement_le
    {retained : ReciprocalPreparation charts rows reciprocalStart}
    {chart : Fin products.components.components.length} {disk : Disk diskIndex word}
    {rim : Fin word.length → ChartParameter retained chart}
    (diskPreparation : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (ordinary : LeafPrimitives rows models ordinaryStage)
    (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {edge : OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    {movementStart : Nat} {grid : BoundaryGrid retained neighborhoods higher movementStart}
    {widths : Option (List Rational)} {payment : OuterRadius retained widths}
    {source : Fin grid.sources.positions.length}
    {sourceCoords : Occurrence.Coordinates (grid.occurrences.get source)}
    {sheet : Fin degree.value} {requested : Nat} {firstClock lastClock : Subdivision.Endpoint}
    (first : BoundaryGrid.ComponentPoint grid payment source sourceCoords sheet requested firstClock)
    (last : BoundaryGrid.ComponentPoint grid payment source sourceCoords sheet requested lastClock)
    (firstComponent : first.component = chart) (lastComponent : last.component = chart)
    (firstTime lastTime : Subdivision.Endpoint) (firstStage lastStage : Nat)
    (firstRead : first.point.val = Affine.line
      ((refined.mesh cell).vertices.coordinate host.edge.start)
      ((refined.mesh cell).vertices.coordinate host.edge.finish -
        (refined.mesh cell).vertices.coordinate host.edge.start) firstTime.parameter)
    (lastRead : last.point.val = Affine.line
      ((refined.mesh cell).vertices.coordinate host.edge.start)
      ((refined.mesh cell).vertices.coordinate host.edge.finish -
        (refined.mesh cell).vertices.coordinate host.edge.start) lastTime.parameter) :
    BoundaryGrid.ComponentPoint.SignedPrimitiveIncrementBound (component := chart) first last
      diskPreparation.2.2.1.1.val.primitive (ordinary.atHost cell host).primitive firstStage lastStage :=
  let qPrimitive := diskPreparation.2.2.1.1.val
  let affine := ordinary.atHost cell host
  let position := coordinates.hostPosition cell host
  let domain := (((models.get cell).get position.1).get position.2.1).2.val.aligned.domain.2.val
  let hostInside := models.host_ends_inside ordered cell host
  let firstInside : domain.Contains first.point.val :=
    (congrArg domain.Contains firstRead).mpr (Box.contains_line hostInside.1 hostInside.2 firstTime.inside)
  let lastInside : domain.Contains last.point.val :=
    (congrArg domain.Contains lastRead).mpr (Box.contains_line hostInside.1 hostInside.2 lastTime.inside)
  first.signedPrimitiveIncrement_le last firstComponent lastComponent qPrimitive.primitive affine.primitive
    firstInside lastInside firstStage lastStage

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
