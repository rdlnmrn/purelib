module

public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Ambient
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Subinterval
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation
import Purelib.Geometry.Rational.Affine
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.MixedView
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Signed subinterval of the actual retained native ordinary host -/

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
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- The affine host's actual reversed displacement scales with the normalized clock difference. -/
private theorem reverse_line_normSq (origin finish : Canonical) (first last : Fraction.Rational) :
    normSq (Affine.line origin (finish - origin) (1 - last) - Affine.line origin (finish - origin) (1 - first)) =
      normSq (Affine.line origin (finish - origin) 1 - Affine.line origin (finish - origin) 0) *
        (last - first) ^ 2 := by
  rw [Affine.normSq_line_sub, Affine.line_one, Affine.line_zero]
  ring1

set_option cleanup.letToHave false in
/-- Use the same original fine host and its selected polynomial in a paid branch subinterval.

The independent coordinate and short-span inputs are the paid cap
observations. The opposite affine polynomial is read directly from
the original retained fine host, and its stop supplies the matching
original ordinary query and reciprocal row observation.
-/
public theorem host_paid_signed_increment_le_of_step
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (primitives : CellMeshes.Refinement.Coordinates.LeafPrimitives
      (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models stage)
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
    (inverseDepth reciprocalDepth firstStage lastStage : Nat)
    (inversePaid : quarterRadius 1 firstStage ≤ support.anchor.targetBudget)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor branchSource.neighborhoods.sheetsPositive inverseDepth reciprocalDepth)
      support.cap.box)
    {ordinaryLower tolerance reciprocalTarget firstError lastError widthScale : Fraction.Rational}
    {capSeed ordinarySeedClock : Nat} :
    let step := lastTime - firstTime
    let hostStart := entry.hostPoint fine spatial words (1 - lastTime)
    let hostStop := entry.hostPoint fine spatial words (1 - firstTime)
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPosition)
    let position := coordinates.hostPosition cell host
    let saved := (((models.get cell).get position.1).get position.2.1).2.val
    let ordinaryBox := saved.aligned.domain.2.val
    let ordinary := Curve.RowPolynomials.BoundaryPrimitive.mixedPrimitive rows
      (entry.hostPrimitive spatial words primitives)
    let targetScale := normSq (entry.hostPoint fine spatial words 1 - entry.hostPoint fine spatial words 0)
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin := (model.separation higher).margin
    let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (model.box branch)
    let taylor := denseTaylorRemainderBound power (model.box branch)
    let sourceScale := widthScale ^ 2
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let residual := quarterRadius 1 lastStage + quarterRadius 1 firstStage
    let chordResidual := 2 * (128 * inverseFactor * residual ^ 2 + 8 * residual / margin) +
      4 * (firstError + lastError)
    let widthError := rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth firstStage
    let targetBound := denseEvalNormBound ordinary.polynomial ordinaryBox
    let hostUnit := EdgeBank.Entry.orientedTime_inside true firstUnit
    ∀ (query : CellMeshes.Refinement.Coordinates.SourceQuery fine coordinates assembly
      (CellMeshes.Refinement.Coordinates.sourceOfHost fine assembly cell host) (1 - firstTime) hostUnit),
      normSq (last - input.sample inputStage) ≤ (widthScale * step) ^ 2 →
      normSq (firstCoordinate.paidReading firstStage - hostStop) ≤ firstError →
      normSq (lastCoordinate.paidReading lastStage - hostStart) ≤ lastError →
      ∀ (observation : ReciprocalObservation input query.get.geometric
        (ordinary.model.value.eval hostStop) ordinaryLower tolerance capSeed ordinarySeedClock reciprocalTarget),
      observation.1.leftIndex ≤ inputStage →
      let coefficientBound := Cap.FixedSlopeSupport.ordinaryTangentCoefficientError rows
        domains.val.bank.ambient observation.2.2.val firstError (2 * (tolerance + reciprocalTarget))
        (firstCoordinate.paidSlope.sample firstStage)
      normSq ((capPrimitive.value.eval last - capPrimitive.value.eval (input.sample inputStage)) +
        (ordinary.primitive.value.eval hostStop - ordinary.primitive.value.eval hostStart)) ≤
        (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
          (4 * capPrimitive.remainderBound * sourceScale ^ 2 +
            8 * ordinary.primitive.remainderBound * targetScale ^ 2 +
            8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro step hostStart hostStop selected globalPosition cell host position saved ordinaryBox ordinary targetScale
    model branch margin inverseFactor power lipschitz taylor sourceScale chordQuartic residual chordResidual
    widthError targetBound hostUnit query capSpan firstPaid lastPaid observation afterReciprocal coefficientBound
  have nativeStart := entry.host_primitive_point_inside spatial words models ordered
    (EdgeBank.Entry.orientedTime_inside true lastUnit)
  have nativeStop := entry.host_primitive_point_inside spatial words models ordered hostUnit
  have baseInside : domains.val.bank.ambient.Contains (firstCoordinate.paidReading firstStage) :=
    domains.val.bank.root_refines_ambient.contains (firstCoordinate.paidReading_inside_largeSquare higher firstStage)
  have hostAmbient : domains.val.bank.ambient.Contains hostStop :=
    entry.hostPoint_inside_ambient_of_query spatial words coordinates assembly (1 - firstTime) hostUnit query
  have hostSpan : normSq (hostStart - hostStop) ≤ targetScale * step ^ 2 := by
    apply le_of_eq
    dsimp only [hostStart, hostStop, targetScale, step, RefinedEntry.hostPoint]
    exact reverse_line_normSq _ _ firstTime lastTime
  have measured := Cap.FixedSlopeSupport.signed_paid_increment_le_of_step
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (input := input) (inputStage := inputStage)
    (last := last) (hostStart := hostStart) (hostStop := hostStop)
    (ordinaryStream := query.get.geometric) (ordinaryLower := ordinaryLower) (tolerance := tolerance)
    (reciprocalTarget := reciprocalTarget) (capSeed := capSeed) (ordinarySeed := ordinarySeedClock)
    (firstError := firstError) (lastError := lastError) (widthScale := widthScale)
    (targetScale := targetScale) (step := step)
    support rows firstInside lastInside firstCoordinate lastCoordinate
    firstNonzero inverseDepth reciprocalDepth firstStage lastStage inversePaid
    capPrimitive ordinary nativeStart nativeStop domains.val.bank.ambient baseInside hostAmbient
    observation afterReciprocal firstPaid lastPaid capSpan hostSpan
  exact measured

end ParameterPath.Polygon.BoundaryCurve.RefinedEntry

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
