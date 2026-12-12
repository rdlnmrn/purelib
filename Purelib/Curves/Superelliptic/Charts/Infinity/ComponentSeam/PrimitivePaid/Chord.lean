module

import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam.Primitive.Paid
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Finite mixed seam payment from the original box and chord bounds -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedPullbackError_le_of_chord)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound)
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

set_option cleanup.letToHave false in
/-- Bound the original mixed primitive seam once its same oriented chord is paid.

The two exact coefficient box bounds control the finite derivative defect.
The existing endpoint comparison supplies its separate retained tail.
Both ordinary and disk values come from the original primitive caches.
-/
public theorem DiskRimPreparation.mixed_rim_host_le_of_chord
    {retained : ReciprocalPreparation charts rows reciprocalStart}
    {chart : Fin products.components.components.length} {disk : Disk diskIndex word}
    {rim : Fin word.length → ChartParameter retained chart}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length)
    (ordinary : LeafPrimitives rows models ordinaryStage)
    (ordered : sources.depth ≤ chosenDepth)
    (cell : Fin faces.regulars.length) {edge : OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge)
    (last : ChartParameter retained chart)
    {left right : GeometricApproximation} {leftStart rightStart : Nat} {target : Rational}
    (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    (finishStage : Nat) (later : paid.leftIndex ≤ finishStage)
    (finishRead : last.val.sample finishStage = left.sample finishStage) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    (startRead : (rim next).val.sample observationStage = right.sample observationStage) →
    let face := Fin.cast disk.word_length.symm position
    let startSample := (saved.2.1.val face).val
    let finishSample := last.val.sample finishStage
    let reciprocal := saved.2.2.1.1.val
    let point := (refined.mesh cell).vertices.coordinate
    let startPoint := point host.edge.start
    let finishPoint := point host.edge.finish
    let affine := (ordinary.atHost cell host).primitive
    let corners := saved.2.2.2.val face
    let tangent := -(curve.infinityBasePower : Canonical) *
      (finishSample ^ (curve.infinityBasePower + 1))⁻¹
    let endpointError := denseLipschitzBound reciprocal.primitive.value (retained.seed chart).domain *
      (2 * (target + quarterRadius right.errorScale observationStage))
    let displacement := normSq (startSample - finishSample)
    let affineDisplacement := normSq (startPoint - finishPoint)
    let sourceBound := denseEvalNormBound reciprocal.polynomial (retained.seed chart).domain
    let nativePosition := coordinates.hostPosition cell host
    let domain := (((models.get cell).get nativePosition.1).get nativePosition.2.1).2.val.aligned.domain.2.val
    let targetBound := denseEvalNormBound (ordinary.atHost cell host).polynomial domain
    ∀ chordBound : Rational,
      normSq (startPoint - finishPoint - tangent * (startSample - finishSample)) ≤ chordBound →
      let pullback := 4 * (reciprocal.primitive.remainderBound * displacement ^ 2 + 0 * displacement) +
        4 * (2 * (sourceBound + targetBound * normSq tangent) * displacement +
          2 * (affine.remainderBound * affineDisplacement ^ 2 + targetBound * chordBound))
      normSq ((corners 2 - corners 1) + (affine.value.eval finishPoint - affine.value.eval startPoint)) ≤
        2 * (endpointError + pullback) := by
  intros next startRead face startSample finishSample reciprocal point startPoint finishPoint affine corners
    tangent endpointError displacement affineDisplacement sourceBound nativePosition domain targetBound chordBound chord
    pullback
  have ordinaryInside := models.host_ends_inside ordered cell host
  have finer := signedPullbackError_le_of_chord
    (sourceStart := finishSample) (sourceStop := startSample)
    (targetStart := startPoint) (targetStop := finishPoint) (tangent := tangent)
    reciprocal.primitive affine
    (last.property finishStage) ordinaryInside.2 chordBound chord
  have original := saved.mixed_rim_host_le position ordinary ordered cell host last paid finishStage later
    finishRead startRead
  exact original.trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl endpointError) finer)
    (by decide))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
