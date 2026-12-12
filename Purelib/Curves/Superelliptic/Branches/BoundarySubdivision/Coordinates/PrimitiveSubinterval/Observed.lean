module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Observation
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Subinterval
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed pullback on the original paid host reciprocal observation -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation
open Purelib.Roots
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve.RefinedEntry

open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Curve.RowPolynomials.BoundaryPrimitive (ReciprocalObservation)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

variable {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Fraction.Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current ordinarySeed : Nat}

variable {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current ordinarySeed}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

set_option cleanup.letToHave false in
/-- Apply the signed estimate to the exact reciprocal observation of a selected native fine host.

The saved host supplies the modeled inverse, named query and its
original lower bound and clock. The cap parameters use one common
sample stage and retain their original complementary host orientations.
-/
public theorem host_observed_signed_increment_le_of_step
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {tolerance : Fraction.Rational}
    (paid : CellMeshes.Refinement.Coordinates.LeafRefinements
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}
    (assembly : meshes.Incidence)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    {input : GeometricApproximation} {inputStage : Nat} {last : Canonical}
    (firstInside : support.cap.box.Contains (input.sample inputStage))
    (lastInside : support.cap.box.Contains last)
    {firstCoordinateInside : (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (input.sample inputStage)}
    {lastCoordinateInside : (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains last}
    (firstCoordinate : Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (input.sample inputStage) firstCoordinateInside)
    (lastCoordinate : Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      last lastCoordinateInside)
    (firstNonzero : input.sample inputStage ≠ 0)
    (inverseDepth reciprocalDepth : Nat)
    (inversePaid : quarterRadius 1 inputStage ≤ support.anchor.targetBudget)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor branchSource.neighborhoods.sheetsPositive inverseDepth reciprocalDepth)
      support.cap.box)
    {reciprocalTarget firstError lastError widthScale : Fraction.Rational} {capSeed : Nat}
    (query : entry.HostQuery spatial words coordinates assembly (1 - firstTime)
      (EdgeBank.Entry.orientedTime_inside true firstUnit))
    (observed : entry.HostReciprocalAtClock spatial words paid primitives assembly (1 - firstTime)
      (EdgeBank.Entry.orientedTime_inside true firstUnit) query input capSeed reciprocalTarget)
    (afterReciprocal : observed.1.leftIndex ≤ inputStage) :
    let step := lastTime - firstTime
    let sourceScale := widthScale ^ 2
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin := (model.separation higher).margin
    let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (model.box branch)
    let taylor := denseTaylorRemainderBound power (model.box branch)
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let residual := quarterRadius 1 inputStage + quarterRadius 1 inputStage
    let chordResidual := 2 * (128 * inverseFactor * residual ^ 2 + 8 * residual / margin) +
      4 * (firstError + lastError)
    let widthError := rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth inputStage
    let targetBound := entry.hostDensityNorm spatial words primitives
    let coefficientBound := Cap.FixedSlopeSupport.ordinaryTangentCoefficientError rows
      domains.val.bank.ambient observed.2.2.val firstError (2 * (tolerance + reciprocalTarget))
      (firstCoordinate.paidSlope.sample inputStage)
    normSq (last - input.sample inputStage) ≤ (widthScale * step) ^ 2 →
    normSq (firstCoordinate.paidReading inputStage - entry.hostPoint fine spatial words (1 - firstTime)) ≤ firstError →
    normSq (lastCoordinate.paidReading inputStage - entry.hostPoint fine spatial words (1 - lastTime)) ≤ lastError →
    normSq ((capPrimitive.value.eval last - capPrimitive.value.eval (input.sample inputStage)) +
      entry.hostReverseIncrement spatial words primitives firstTime lastTime) ≤
        (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
          (4 * capPrimitive.remainderBound * sourceScale ^ 2 +
            entry.hostReverseQuartic spatial words primitives + 8 * targetBound * chordQuartic) *
            (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro step sourceScale model branch margin inverseFactor power lipschitz taylor chordQuartic residual chordResidual
    widthError targetBound coefficientBound capSpan firstPaid lastPaid
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
  let position := @CellMeshes.Refinement.Coordinates.hostPosition (cells.depth + common)
    ⟨sheets, neighborhoods.sheetsPositive⟩ DegreeShape curve neighborhoods higher domains.val.bank
    faces frames edges cells fine coordinates cell _ host
  let payment := paid.get cell position
  exact entry.host_paid_signed_increment_le_of_step spatial words primitives ordered assembly
    (firstTime := firstTime) (lastTime := lastTime) firstUnit lastUnit support
    (input := input) (inputStage := inputStage) (last := last)
    firstInside lastInside firstCoordinate lastCoordinate firstNonzero inverseDepth reciprocalDepth
    inputStage inputStage inversePaid capPrimitive (ordinaryLower := payment.lower)
    (tolerance := tolerance) (reciprocalTarget := reciprocalTarget)
    (firstError := firstError) (lastError := lastError) (widthScale := widthScale)
    (capSeed := capSeed) (ordinarySeedClock := payment.clock.stage)
    query capSpan firstPaid lastPaid observed afterReciprocal

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
