module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed pullback of the retained ordinary and reciprocal primitive increments -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedPullbackError signed_pullback_pair_error_le)
open Purelib.Curves.Superelliptic.Charts.Infinity (RootProducts)
open RootProducts (ComponentCoordinates)
open ComponentCoordinates (ReciprocalPreparation)
open ReciprocalPreparation.BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (BranchGrid)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Data.Rat.Fraction (Rational)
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

/-- Bound the two signed primitive increments using their actual finite pullback defects.

The reciprocal increment runs from the paid finish sample to the cached
start sample, opposite to the ordinary host. The pullback multiplier is
the inverse-power base derivative evaluated at the finish sample. The
bound uses the actual coefficient and displacement defects of the two
retained models, with zero additional reciprocal reading error.
-/
public theorem DiskRimPreparation.ordinary_host_pullback_le
    {retained : ReciprocalPreparation charts rows reciprocalStart}
    {chart : Fin products.components.components.length} {disk : Disk diskIndex word}
    {rim : Fin word.length → ChartParameter retained chart}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length)
    (ordinary : LeafPrimitives rows models ordinaryStage)
    (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {edge : OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (last : ChartParameter retained chart) (finishStage : Nat) :
    let face := Fin.cast disk.word_length.symm position
    let startSample := saved.2.1.val face
    let finishSample := last.val.sample finishStage
    let mixed := saved.2.2.1.1.val
    let point := (refined.mesh cell).vertices.coordinate
    let startPoint := point host.edge.start
    let finishPoint := point host.edge.finish
    let affine := (ordinary.atHost cell host).primitive
    let tangent := -(curve.infinityBasePower : Canonical) *
      (finishSample ^ (curve.infinityBasePower + 1))⁻¹
    let density := mixed.polynomial.eval finishSample
    normSq ((mixed.primitive.value.eval startSample.val - mixed.primitive.value.eval finishSample) +
        (affine.value.eval finishPoint - affine.value.eval startPoint)) ≤
      signedPullbackError mixed.primitive affine
        finishSample startSample.val startPoint finishPoint tangent density 0 := by
  intros face startSample finishSample mixed point startPoint finishPoint affine tangent density
  have inside := models.host_ends_inside ordered cell host
  have width : normSq (density - density) ≤ (0 : Rational) := by
    rw [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero]
  exact signed_pullback_pair_error_le mixed.primitive affine
    (last.property finishStage) startSample.property inside.1 inside.2 tangent density 0 width

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
