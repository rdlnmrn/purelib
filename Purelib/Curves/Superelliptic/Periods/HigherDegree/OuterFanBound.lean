module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.CornerValues
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Observed
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Quantities
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Word
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Residual
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Observation
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Endpoints
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Polynomial.Power.Gaussian

/-! # Measured outer-fan word increment bound and stage selection directly on `RefinedEntry` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (ChartDomains)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces (CellMeshes)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafRefinements LeafPrimitives prepareSource)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport (prepareStepResidual)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
  (residualCoefficient readingResidualScale stepBaseAllowance stepBaseAllowance_positive stepResidual_lt)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle (BranchOverlaps)
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath (Polygon)
open ParameterPath.Polygon
open ParameterPath.Polygon.BoundaryCurve (RefinedEntry)
open ParameterPath.SpatialRefinement (FineWords)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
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
  {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Rational}
  {square : Box} {overlaps : BranchOverlaps cycle start square}
  {path : ParameterPath overlaps requested} {polygon : Polygon path}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {commonSaved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length =>
      BoundaryCurve.subdivision polygon index)).reverse}}
  {fineSewing : fineExteriors.Sewing} {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {fineIdentified : fineSewing.Vertices fineVertices} {meshes : fineIdentified.Meshes}
  {coordinates : CellMeshes.Refinement.Coordinates fine}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart}

/-- Combine `(allowance / 2) * (1 - 0)^2 + allowance / 2 = allowance`. -/
private theorem half_unit_add_half (allowance : Rational) :
    (allowance / 2) * (Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2 +
      allowance / 2 = allowance :=
  (congrArg (fun x => (allowance / 2) * x + allowance / 2) unit_endpoint_span).trans
    ((congrArg (· + allowance / 2) (Rat.Fraction.Field.mul_one_direct _)).trans (half_add_half allowance))

set_option cleanup.letToHave false in
/-- Bound the full mixed seam increment along a unit endpoint word directly on `RefinedEntry`. -/
public theorem refinedEntry_unit_word_increment_lt
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor branchSource.neighborhoods.sheetsPositive (2 * capDepth) capDepth)
      support.cap.box)
    {allowance sourceBound radBound slopeBound widthScale quartic baseTarget recTarget : Rational}
    (allowancePos : 0 < allowance)
    {wordStart residualStart sampleStage : Nat}
    (wordPayment : Selection
      (quartic * ((Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2) ^ 2)
      wordStart ((allowance / 2) / 2))
    (word : Subdivision.EndpointWord wordPayment.stage Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (capInput : Fin word.val.length → GeometricApproximation)
    (capInside : ∀ i : Fin word.val.length,
      support.cap.box.Contains ((capInput i).sample sampleStage) ∧ (capInput i).sample sampleStage ≠ 0)
    (coordInside : ∀ i : Fin word.val.length,
      (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        ((capInput i).sample sampleStage))
    (coordAt : ∀ i : Fin word.val.length,
      Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        ((capInput i).sample sampleStage) (coordInside i))
    (ordinary : ∀ i : Fin word.val.length,
      entry.HostQuery spatial words coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside))
    (observed : ∀ i : Fin word.val.length,
      entry.HostReciprocalAtClock spatial words paid primitives assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)
        (ordinary i) (capInput i) 0 recTarget)
    (afterReciprocal : ∀ i : Fin word.val.length, (observed i).1.leftIndex ≤ sampleStage)
    (hRad : ∀ cell r s,
      let b := (((models.get cell).get r).get s).2.val.region.bound
      max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound)
    (baseReading : ∀ i : Fin word.val.length,
      normSq ((coordAt i).paidReading sampleStage - entry.hostPoint fine spatial words (1 - (word.get i).parameter)) ≤
        baseTarget)
    (spans : ∀ edge : Fin (Subdivision.dyadicEdges wordPayment.stage
        Subdivision.Endpoint.first Subdivision.Endpoint.last).length,
      let before := word.leftIndex edge
      let after := word.rightIndex edge
      normSq ((capInput after).sample sampleStage - (capInput before).sample sampleStage) ≤
        (widthScale * ((word.get after).parameter - (word.get before).parameter)) ^ 2)
    (anchorGe : support.anchor.stage ≤ sampleStage) :
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin := (model.separation higher).margin
    let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (model.box branch)
    let taylor := denseTaylorRemainderBound power (model.box branch)
    let sourceScale := widthScale ^ 2
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let targetBound := entry.hostDensityNorm spatial words primitives
    let rawQuartic := 4 * capPrimitive.remainderBound * sourceScale ^ 2 +
      entry.hostReverseQuartic spatial words primitives + 8 * targetBound * chordQuartic
    let wordAllowance := Subdivision.EndpointWord.incrementObservationAllowance wordPayment.stage (allowance / 2)
    let ambient := domains.val.bank.ambient
    let baseBound := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
    let varBound := rows.reciprocalVariationBound ambient radBound
    let req := requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0
    rawQuartic ≤ quartic →
    req.wordStart ≤ wordPayment.stage →
    baseTarget = stepBaseAllowance targetBound wordAllowance →
    recTarget = req.recTarget →
    sourceScale ≤ sourceBound →
    normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound →
    ordTol ≤ req.ordTol →
    rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth sampleStage ≤
      (allowance / 2) / (8 * max 1 sourceBound) →
    ∀ (residual : Selection (residualCoefficient targetBound * readingResidualScale inverseFactor margin)
      residualStart (wordAllowance / 2)),
      residual.stage ≤ sampleStage →
    normSq ((capPrimitive.value.eval ((capInput word.last).sample sampleStage) -
      capPrimitive.value.eval ((capInput word.first).sample sampleStage)) +
      entry.hostReverseIncrement spatial words primitives
        Subdivision.Endpoint.first.parameter Subdivision.Endpoint.last.parameter) < allowance := by
  intro model branch margin inverseFactor power lipschitz taylor sourceScale chordQuartic targetBound
    rawQuartic wordAllowance ambient baseBound varBound req quarticPaid wordGe baseEq recEq
    sourceLe hSlope hOrd widthBound residual residualGe
  have inversePaid : quarterRadius 1 sampleStage ≤ support.anchor.targetBudget :=
    (quarterRadius_antitone (by decide) anchorGe).trans support.anchor.paid
  have targetNonneg := entry.hostDensityNorm_nonnegative spatial words primitives ordered
  have small := stepResidual_lt targetNonneg residual residualGe
  have absolute : 8 * targetBound * (2 * (128 * inverseFactor *
      (quarterRadius 1 sampleStage + quarterRadius 1 sampleStage) ^ 2 +
      8 * (quarterRadius 1 sampleStage + quarterRadius 1 sampleStage) / margin) +
      4 * (baseTarget + baseTarget)) ≤ wordAllowance := by
    rw [baseEq]
    exact small.le
  have stepBound := entry.host_paid_signed_increment_lt_of_word spatial words primitives capPrimitive
    wordPayment word capInput (fun _ => sampleStage) (allowance / 2) (by
      intro edge
      let before := word.leftIndex edge
      let after := word.rightIndex edge
      let step := (word.get after).parameter - (word.get before).parameter
      let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
      let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
      let cell := (boundary.occurrence selected.source.position).face
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
      let pos := CellMeshes.Refinement.Coordinates.hostPosition (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        coordinates cell host
      let savedModel := (((models.get cell).get pos.1).get pos.2.1).2.val
      let payment := paid.get cell pos
      let mixed := primitives.atHost cell host
      have radBounds : 0 ≤ max (1 + 4 / savedModel.region.bound) (payment.lower / 4)⁻¹ ∧
          max (1 + 4 / savedModel.region.bound) (payment.lower / 4)⁻¹ ≤ radBound :=
        radius_bound_of_eq savedModel.region.positive rfl payment.1.property.1 (hRad cell pos.1 pos.2.1)
      have radNonneg : 0 ≤ radBound := radBounds.1.trans radBounds.2
      have ends := CellMeshes.Refinement.Coordinates.LeafModels.host_ends_inside (curve := curve)
        (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := coordinates)
        (sources := sources) models ordered cell host
      have inside := Box.contains_line ends.1 ends.2 (EdgeBank.Entry.orientedTime_inside true (word.get before).inside)
      have modelUpper : normSq (mixed.model.value.eval _) ≤ radBound :=
        (mixed.model_normSq_le inside).trans ((Basic.le_max_left _ _).trans radBounds.2)
      have floorPos : 0 < payment.lower / 4 := Field.div_pos_direct payment.1.property.2 (by decide)
      let obsBefore := observed before
      let reboundBefore : entry.HostReciprocalAtClock spatial words paid primitives assembly
          (1 - (word.get before).parameter) (EdgeBank.Entry.orientedTime_inside true (word.get before).inside)
          (ordinary before) (capInput before) 0 recTarget :=
        ⟨obsBefore.1, obsBefore.2.1, ⟨radBound, radNonneg, modelUpper, fun st ge =>
          ⟨(obsBefore.2.2.property.2.2 st ge).1,
            (Gaussian.Norm.Reciprocal.normSq_le floorPos (obsBefore.2.2.property.2.2 st ge).1).trans
              ((Basic.le_max_right _ _).trans radBounds.2),
            (obsBefore.2.2.property.2.2 st ge).2.2⟩⟩⟩
      have measured := entry.host_observed_signed_increment_le_of_step spatial words paid primitives ordered assembly
        (word.get before).inside (word.get after).inside support
        (capInside before).1 (capInside after).1 (coordAt before) (coordAt after) (capInside before).2
        (2 * capDepth) capDepth inversePaid capPrimitive (ordinary before) reboundBefore (afterReciprocal before)
        (spans edge) (baseReading before) (baseReading after)
      have quadRaw := outerFan_quad_le_target (targetBound := targetBound) rows ambient allowancePos
        radNonneg (Basic.le_refl radBound)
        ((branch_paidSlope_normSq_le (higher := higher) (coordAt before) sampleStage).trans hSlope)
        (Arithmetic.sq_nonneg_direct widthScale) sourceLe ordTolPos wordGe widthBound hOrd
      have quadLe := transport_le_two baseEq recEq
        (fun bt rt => 4 * (rows.polynomialDensityError support.anchor support.cap.box
          (2 * capDepth) capDepth sampleStage +
          Cap.FixedSlopeSupport.ordinaryTangentCoefficientError rows ambient radBound bt
            (2 * (ordTol + rt)) ((coordAt before).paidSlope.sample sampleStage)) * sourceScale) quadRaw
      have firstTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct quadLe (Arithmetic.sq_nonneg_direct step)
      have secondTerm := Arithmetic.mul_le_mul_of_nonneg_right_direct quarticPaid
        (Arithmetic.sq_nonneg_direct (step ^ 2))
      exact measured.trans (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct firstTerm secondTerm) absolute))
  exact stepBound.trans_eq (half_unit_add_half allowance)

set_option cleanup.letToHave false in
/-- Nonnegative quartic coefficient for one `RefinedEntry` edge (opaque to importers). -/
public def entryQuartic
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale : Rational) : Rational :=
  let capPrim := (support.prepareCornerPrimitive rows capDepth).1
  let model := support.cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let margin := (model.separation higher).margin
  let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
  let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
  let lipschitz := denseLipschitzBound power (model.box branch)
  let taylor := denseTaylorRemainderBound power (model.box branch)
  let sourceScale := widthScale ^ 2
  let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
  let targetBound := entry.hostDensityNorm spatial words primitives
  let rawQuartic := 4 * capPrim.remainderBound * sourceScale ^ 2 +
    entry.hostReverseQuartic spatial words primitives + 8 * targetBound * chordQuartic
  max 0 rawQuartic

set_option cleanup.letToHave false in
/-- The raw quartic expression is bounded above by `entryQuartic`. -/
public theorem entryQuartic_ge
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale : Rational) :
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin := (model.separation higher).margin
    let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨sheets, model.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (model.box branch)
    let taylor := denseTaylorRemainderBound power (model.box branch)
    let sourceScale := widthScale ^ 2
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let targetBound := entry.hostDensityNorm spatial words primitives
    4 * capPrim.remainderBound * sourceScale ^ 2 +
      entry.hostReverseQuartic spatial words primitives + 8 * targetBound * chordQuartic ≤
      entryQuartic entry spatial words rows primitives support capDepth widthScale :=
  Basic.le_max_right 0 _

set_option cleanup.letToHave false in
/-- Uniform word-depth start derived from scalar pre-stage bounds. -/
@[expose] public def entryWordStart
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (sourceBound radBound slopeBound allowance : Rational) (allowancePos : 0 < allowance) : Nat :=
  let ambient := domains.val.bank.ambient
  let baseBound := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
  let varBound := rows.reciprocalVariationBound ambient radBound
  (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0).wordStart

set_option cleanup.letToHave false in
/-- Select the unit endpoint word for one `RefinedEntry` edge without exposing the raw quartic formula. -/
public def prepareEntryWord
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance) :
    Selection
      (entryQuartic entry spatial words rows primitives support capDepth widthScale *
        ((Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2) ^ 2)
      (entryWordStart (domains := domains) rows sourceBound radBound slopeBound allowance allowancePos)
      ((allowance / 2) / 2) :=
  let quartic := entryQuartic entry spatial words rows primitives support capDepth widthScale
  let quarticNonneg : 0 ≤ quartic * ((Subdivision.Endpoint.last.parameter -
      Subdivision.Endpoint.first.parameter) ^ 2) ^ 2 :=
    Arithmetic.mul_nonneg_direct (Basic.le_max_left 0 _) (Arithmetic.sq_nonneg_direct _)
  let targetPos : 0 < (allowance / 2) / 2 :=
    Field.div_pos_direct (Field.div_pos_direct allowancePos (by decide)) (by decide)
  Selection.build _ quarticNonneg
    (entryWordStart (domains := domains) rows sourceBound radBound slopeBound allowance allowancePos)
    ((allowance / 2) / 2) targetPos

set_option cleanup.letToHave false in
/-- Positive base-reading target for one `RefinedEntry` edge at a selected word depth. -/
@[expose] public def entryBaseTarget
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    (wordStage : Nat) (allowance : Rational) (allowancePos : 0 < allowance) :
    { target : Rational // 0 < target } :=
  let targetBound := entry.hostDensityNorm spatial words primitives
  let wordAllowance := Subdivision.EndpointWord.incrementObservationAllowance wordStage (allowance / 2)
  let wordAllowancePos : 0 < wordAllowance :=
    Subdivision.EndpointWord.incrementObservationAllowance_positive wordStage
      (Field.div_pos_direct allowancePos (by decide))
  ⟨stepBaseAllowance targetBound wordAllowance, stepBaseAllowance_positive targetBound wordAllowancePos⟩

set_option cleanup.letToHave false in
/-- Positive reciprocal-comparison target derived from scalar pre-stage bounds. -/
@[expose] public def entryRecTarget
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (sourceBound radBound slopeBound allowance : Rational) (allowancePos : 0 < allowance) :
    { target : Rational // 0 < target } :=
  let ambient := domains.val.bank.ambient
  let baseBound := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
  let varBound := rows.reciprocalVariationBound ambient radBound
  let req := requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0
  ⟨req.recTarget, req.recTargetPos⟩

set_option cleanup.letToHave false in
/-- Select the step-residual observation stage for one `RefinedEntry` edge. -/
@[expose] public def prepareEntryResidual
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (wordStage : Nat) (allowance : Rational) (allowancePos : 0 < allowance) :=
  let model := support.cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let margin := (model.separation higher).margin
  let inverseFactor := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
  let targetBound := entry.hostDensityNorm spatial words primitives
  let wordAllowance := Subdivision.EndpointWord.incrementObservationAllowance wordStage (allowance / 2)
  let wordAllowancePos : 0 < wordAllowance :=
    Subdivision.EndpointWord.incrementObservationAllowance_positive wordStage
      (Field.div_pos_direct allowancePos (by decide))
  prepareStepResidual targetBound inverseFactor margin wordAllowance 0 wordAllowancePos

set_option cleanup.letToHave false in
/-- Materialize the ordinary host queries along one unit endpoint word on `RefinedEntry`. -/
public def prepareEntryOrdinary
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (assembly : Incidence meshes) {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last) :
    DependentVector (fun i : Fin word.val.length =>
      entry.HostQuery spatial words coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)) :=
  let hostSrc := entry.hostSource spatial words assembly
  DependentVector.ofFn fun i =>
    prepareSource fine coordinates assembly hostSrc (1 - (word.get i).parameter)
      (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)

set_option cleanup.letToHave false in
/-- Materialize the fine sheet samples along one unit endpoint word on `RefinedEntry`. -/
public def prepareEntrySamples
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last) :
    DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)) :=
  DependentVector.ofFn fun i =>
    entry.prepareFineSamples spatial words (1 - (word.get i).parameter)
      (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)

set_option genInjectivity false in
/-- Parameter-free bundle of positive comparison targets and pre-stage floor for one outer-fan edge. -/
public structure EntryFanTargets : Type where
  /-- Positive base-reading comparison target. -/
  baseTarget : { target : Rational // 0 < target }
  /-- Positive reciprocal-comparison target. -/
  recTarget : { target : Rational // 0 < target }
  /-- Common pre-stage floor covering anchor, cap depth, and residual stages. -/
  floor : Nat

set_option cleanup.letToHave false in
/-- Materialize the targets and pre-stage floor for one `RefinedEntry` edge. -/
public def prepareEntryFanTargets
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth wordStage : Nat) (sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance) : EntryFanTargets :=
  let baseTarget := entryBaseTarget entry spatial words rows primitives wordStage allowance allowancePos
  let recTarget := entryRecTarget (domains := domains) rows sourceBound radBound slopeBound allowance allowancePos
  let residual := prepareEntryResidual entry spatial words primitives support wordStage allowance allowancePos
  { baseTarget := baseTarget
    recTarget := recTarget
    floor := max (max support.anchor.stage capDepth) residual.stage }

set_option cleanup.letToHave false in
/-- Specification equalities and floor inequalities for `prepareEntryFanTargets`. -/
public theorem prepareEntryFanTargets_spec
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordStage : Nat}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth wordStage : Nat) (sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance) :
    let t := prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordStage sourceBound radBound slopeBound allowance allowancePos
    let residual := prepareEntryResidual entry spatial words primitives support wordStage allowance allowancePos
    support.anchor.stage ≤ t.floor ∧ capDepth ≤ t.floor ∧ residual.stage ≤ t.floor ∧
      t.baseTarget.val =
        stepBaseAllowance (entry.hostDensityNorm spatial words primitives)
          (Subdivision.EndpointWord.incrementObservationAllowance wordStage (allowance / 2)) ∧
      t.recTarget.val =
        let ambient := domains.val.bank.ambient
        let baseBound := ((sheets - 1 : Nat) : Rational) *
          sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
        let varBound := rows.reciprocalVariationBound ambient radBound
        (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0).recTarget :=
  ⟨(Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _),
    (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_left _ _),
    Nat.Order.le_max_right _ _, rfl, rfl⟩

set_option cleanup.letToHave false in
/-- Combine prepared word, target, and residual bounds on a plain `RefinedEntry`. -/
public theorem preparedEntry_unit_word_increment_le
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat)
    (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance)
    (sampleStage : Nat)
    {wordStart : Nat}
    (wordPayment : Selection
      (entryQuartic entry spatial words rows primitives support capDepth widthScale *
        ((Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2) ^ 2)
      wordStart ((allowance / 2) / 2))
    (word : Subdivision.EndpointWord wordPayment.stage Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (ordinary : DependentVector (fun i : Fin word.val.length =>
      entry.HostQuery spatial words coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (baseTarget recTarget : Rational)
    (capInput : Fin word.val.length → GeometricApproximation)
    (capInside : ∀ i : Fin word.val.length,
      support.cap.box.Contains ((capInput i).sample sampleStage) ∧ (capInput i).sample sampleStage ≠ 0)
    (coordInside : ∀ i : Fin word.val.length,
      (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        ((capInput i).sample sampleStage))
    (coordAt : ∀ i : Fin word.val.length,
      Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        ((capInput i).sample sampleStage) (coordInside i))
    (observed : ∀ i : Fin word.val.length,
      entry.HostReciprocalAtClock spatial words paid primitives assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)
        (ordinary.get i) (capInput i) 0 recTarget)
    (afterRec : ∀ i : Fin word.val.length, (observed i).1.leftIndex ≤ sampleStage)
    (hRad : ∀ cell r s,
      let b := (((models.get cell).get r).get s).2.val.region.bound
      max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound)
    (baseReading : ∀ i : Fin word.val.length,
      normSq ((coordAt i).paidReading sampleStage - entry.hostPoint fine spatial words (1 - (word.get i).parameter)) ≤
        baseTarget)
    (spans : ∀ edge : Fin (Subdivision.dyadicEdges wordPayment.stage
        Subdivision.Endpoint.first Subdivision.Endpoint.last).length,
      let before := word.leftIndex edge
      let after := word.rightIndex edge
      normSq ((capInput after).sample sampleStage - (capInput before).sample sampleStage) ≤
        (widthScale * ((word.get after).parameter - (word.get before).parameter)) ^ 2)
    (floor : Nat) :
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin : Rational := (model.separation higher).margin
    let ambient : Box := domains.val.bank.ambient
    let baseBound : Rational := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
    let varBound : Rational := rows.reciprocalVariationBound ambient radBound
    let req : OuterFanRequirements :=
      requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    let stepObs : Rational := Subdivision.EndpointWord.incrementObservationAllowance wordPayment.stage (allowance / 2)
    let residual := prepareEntryResidual entry spatial words primitives support wordPayment.stage allowance allowancePos
    support.anchor.stage ≤ floor →
    residual.stage ≤ floor →
    floor ≤ sampleStage →
    req.wordStart ≤ wordPayment.stage →
    baseTarget = Cap.FixedSlopeSupport.stepBaseAllowance (entry.hostDensityNorm spatial words primitives) stepObs →
    recTarget = req.recTarget →
    widthScale ^ 2 ≤ sourceBound →
    normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound →
    ordTol ≤ req.ordTol →
    rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth sampleStage ≤
      (allowance / 2) / (8 * max 1 sourceBound) →
    ∀ (capInc : Canonical),
      capInc = capPrim.value.eval ((capInput word.last).sample sampleStage) -
        capPrim.value.eval ((capInput word.first).sample sampleStage) →
      normSq (entry.hostReverseIncrement spatial words primitives 0 1 + capInc) ≤ allowance := by
  intro model branch margin ambient baseBound varBound req capPrim stepObs residual
    anchorLe resLe preFloorGe wordGe baseEq recEq sourceLe hSlope hOrd widthBound capInc capEq
  have measured := refinedEntry_unit_word_increment_lt entry spatial words rows paid ordTolPos primitives ordered
    assembly support capDepth capPrim allowancePos wordPayment word capInput capInside coordInside coordAt
    ordinary.get observed afterRec hRad baseReading spans (anchorLe.trans preFloorGe)
    (entryQuartic_ge entry spatial words rows primitives support capDepth widthScale)
    wordGe baseEq recEq sourceLe hSlope hOrd widthBound
    residual (resLe.trans preFloorGe)
  exact combine_increment_bound capEq measured (Basic.le_refl allowance)

set_option genInjectivity false in
/-- Cap-side word data (pure streams and stage, no `Prop` obligations) passed into `entryPaidStage`. -/
public structure EntryCapWordData
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside))) : Type 1 where
  /-- Cap chart parameter stream at each word vertex. -/
  capInput : Fin word.val.length → GeometricApproximation
  /-- Agreement of each cap stream with the fine host root value. -/
  rootMatch : ∀ i : Fin word.val.length,
    NamedEquivalent (capInput i).toApproximation.toNamed
      (entry.fineValue fine spatial words (samples.get i).1 (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside) (samples.get i).2).name
  /-- Common cap-side stage covering all base payments and the word secant bound. -/
  capStage : Nat

set_option genInjectivity false in
/-- Proof obligations certifying that an `EntryCapWordData` satisfies box, base-reading, and secant bounds. -/
public structure EntryCapWordValid
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (widthScale : Rational) {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (baseTarget : Rational)
    (capData : EntryCapWordData entry spatial words word samples)
    (coordInside : ∀ sampleStage, ∀ i : Fin word.val.length,
      (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        ((capData.capInput i).sample sampleStage))
    (coordAt : ∀ sampleStage, ∀ i : Fin word.val.length,
      Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        ((capData.capInput i).sample sampleStage) (coordInside sampleStage i)) : Prop where
  /-- Every cap sample lies in the fixed-slope cap box and is nonzero. -/
  capInside : ∀ sampleStage, ∀ i : Fin word.val.length,
    support.cap.box.Contains ((capData.capInput i).sample sampleStage) ∧
      (capData.capInput i).sample sampleStage ≠ 0
  /-- Every paid base reading agrees with the host point within `baseTarget`. -/
  baseReading : ∀ sampleStage, capData.capStage ≤ sampleStage → ∀ i : Fin word.val.length,
    normSq ((coordAt sampleStage i).paidReading sampleStage -
      entry.hostPoint fine spatial words (1 - (word.get i).parameter)) ≤ baseTarget
  /-- Every dyadic word step satisfies the scaled outer-secant bound. -/
  spans : ∀ sampleStage, capData.capStage ≤ sampleStage →
    ∀ edge : Fin (Subdivision.dyadicEdges wordDepth
        Subdivision.Endpoint.first Subdivision.Endpoint.last).length,
      let before := word.leftIndex edge
      let after := word.rightIndex edge
      normSq ((capData.capInput after).sample sampleStage - (capData.capInput before).sample sampleStage) ≤
        (widthScale * ((word.get after).parameter - (word.get before).parameter)) ^ 2

set_option genInjectivity false in
/-- Nominal certificate bundling `EntryCapWordValid` with the endpoint evaluation identity. -/
public structure EntryCapWordCert
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (widthScale : Rational) {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (baseTarget : Rational)
    (capData : EntryCapWordData entry spatial words word samples)
    (capEval : Nat → (Canonical → Canonical) → Canonical) : Prop where
  /-- Existential coordinate witness, validity, and endpoint-increment identity. -/
  cert : ∃ (coordInside : ∀ st, ∀ i : Fin word.val.length,
        (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
          ((capData.capInput i).sample st))
      (coordAt : ∀ st, ∀ i : Fin word.val.length,
        Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
          ((capData.capInput i).sample st) (coordInside st i)),
      EntryCapWordValid entry spatial words support widthScale word samples baseTarget
        capData coordInside coordAt ∧
      ∀ (st : Nat) (f : Canonical → Canonical),
        capEval st f =
          f ((capData.capInput word.last).sample st) - f ((capData.capInput word.first).sample st)

set_option cleanup.letToHave false in
/-- Materialize the reciprocal host observations along a unit endpoint word on a plain `RefinedEntry`. -/
public def prepareEntryReciprocals
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (ordinary : DependentVector (fun i : Fin word.val.length =>
      entry.HostQuery spatial words coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (capData : EntryCapWordData entry spatial words word samples)
    (recTarget : Rational) (recPos : 0 < recTarget) :
    DependentVector (fun i : Fin word.val.length =>
      entry.HostReciprocalAtClock spatial words paid primitives assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)
        (ordinary.get i) (capData.capInput i) 0 recTarget) :=
  DependentVector.ofFn fun i =>
    entry.prepareFineHostReciprocal spatial words paid primitives assembly (1 - (word.get i).parameter)
      (EdgeBank.Entry.orientedTime_inside true (word.get i).inside) (ordinary.get i)
      (samples.get i).1 (samples.get i).2 ordered (capData.capInput i) (capData.rootMatch i) 0 recTarget recPos

set_option genInjectivity false in
/-- Scalar bounds required on a plain `RefinedEntry` to discharge its outer-fan increment payment. -/
public structure EntryFanBounds
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current modelStart)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth sampleStage : Nat)
    (ordTol widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance) : Prop where
  /-- Leaf model radius bound. -/
  rad : ∀ cell r s,
    let b := (((models.get cell).get r).get s).2.val.region.bound
    max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound
  /-- Outer secant width-scale square bound. -/
  source : widthScale ^ 2 ≤ sourceBound
  /-- Branch slope bound. -/
  slope :
    let model := support.cap.neighborhoods
    let branch := (faces.holes[hole.val]'hole.isLt).index
    let margin : Rational := (model.separation higher).margin
    normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound
  /-- Ordinary leaf tolerance bound. -/
  ord :
    let ambient : Box := domains.val.bank.ambient
    let baseBound : Rational := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
    let varBound : Rational := rows.reciprocalVariationBound ambient radBound
    let req : OuterFanRequirements :=
      requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0
    ordTol ≤ req.ordTol
  /-- Cap polynomial width-error bound. -/
  width : rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth sampleStage ≤
    (allowance / 2) / (8 * max 1 sourceBound)

set_option cleanup.letToHave false in
/-- Compute the certified sample stage on a plain `RefinedEntry` from its prepared word, targets, and cap data. -/
public def entryPaidStage
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {wordDepth : Nat}
    (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (targets : EntryFanTargets)
    (capData : EntryCapWordData entry spatial words word samples) : Nat :=
  let ordinary := prepareEntryOrdinary (coordinates := coordinates) entry spatial words assembly word
  let recObs := prepareEntryReciprocals entry spatial words rows paid primitives ordered assembly
    word ordinary samples capData targets.recTarget.val targets.recTarget.property
  max (max targets.floor capData.capStage) (recObs.maximum (fun _ r => r.1.leftIndex))

set_option cleanup.letToHave false in
/-- Every stage at or above `entryPaidStage` pays the host-plus-cap increment bound on a plain `RefinedEntry`. -/
public theorem entryPaidStage_paid
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth sampleStage : Nat) (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance)
    {wordStart : Nat}
    (wordPayment : Selection
      (entryQuartic entry spatial words rows primitives support capDepth widthScale *
        ((Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter) ^ 2) ^ 2)
      wordStart ((allowance / 2) / 2))
    (word : Subdivision.EndpointWord wordPayment.stage Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (targets : EntryFanTargets)
    (targetsEq : targets = prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos)
    (wordStartEq : wordStart =
      let ambient : Box := domains.val.bank.ambient
      let baseBound : Rational := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
      let varBound : Rational := rows.reciprocalVariationBound ambient radBound
      (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound allowance allowancePos 0).wordStart)
    (capData : EntryCapWordData entry spatial words word samples)
    (coordInside : ∀ st, ∀ i : Fin word.val.length,
      (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        ((capData.capInput i).sample st))
    (coordAt : ∀ st, ∀ i : Fin word.val.length,
      Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        ((capData.capInput i).sample st) (coordInside st i))
    (valid : EntryCapWordValid entry spatial words support widthScale word samples targets.baseTarget.val
      capData coordInside coordAt)
    (stageGe : entryPaidStage entry spatial words rows paid primitives ordered assembly
      word samples targets capData ≤ sampleStage)
    (bounds : EntryFanBounds (domains := domains) rows models support capDepth sampleStage
      ordTol widthScale sourceBound radBound slopeBound allowance allowancePos) :
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    ∀ (capInc : Canonical),
      capInc = capPrim.value.eval ((capData.capInput word.last).sample sampleStage) -
        capPrim.value.eval ((capData.capInput word.first).sample sampleStage) →
      normSq (entry.hostReverseIncrement spatial words primitives 0 1 + capInc) ≤ allowance := by
  intro capPrim capInc capEq
  subst targetsEq
  let ordinary := prepareEntryOrdinary (coordinates := coordinates) entry spatial words assembly word
  let recObs := prepareEntryReciprocals entry spatial words rows paid primitives ordered assembly
    word ordinary samples capData
    (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).recTarget.val
    (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).recTarget.property
  have tSpec := prepareEntryFanTargets_spec (domains := domains) entry spatial words rows primitives support
    capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos
  have leftGe : max
      (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
        capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).floor
      capData.capStage ≤ sampleStage :=
    (Nat.Order.le_max_left _ _).trans stageGe
  have floorGe :
      (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
        capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).floor ≤ sampleStage :=
    (Nat.Order.le_max_left _ _).trans leftGe
  have capGe : capData.capStage ≤ sampleStage := (Nat.Order.le_max_right _ _).trans leftGe
  have recGe : ∀ i : Fin word.val.length, (recObs.get i).1.leftIndex ≤ sampleStage := fun i =>
    (recObs.get_le_maximum (fun _ r => r.1.leftIndex) i).trans ((Nat.Order.le_max_right _ _).trans stageGe)
  have wordGe := Eq.mp (congrArg (· ≤ wordPayment.stage) wordStartEq) wordPayment.lower
  exact preparedEntry_unit_word_increment_le (domains := domains) entry spatial words rows paid ordTolPos
    primitives ordered assembly support capDepth widthScale sourceBound radBound slopeBound allowance allowancePos
    sampleStage wordPayment word ordinary
    (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).baseTarget.val
    (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).recTarget.val
    capData.capInput (valid.capInside sampleStage) (coordInside sampleStage)
    (coordAt sampleStage) (fun i => recObs.get i) recGe bounds.rad
    (valid.baseReading sampleStage capGe) (valid.spans sampleStage capGe)
    (prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
      capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos).floor
    tSpec.1 tSpec.2.2.1 floorGe wordGe tSpec.2.2.2.1 tSpec.2.2.2.2
    bounds.source bounds.slope bounds.ord bounds.width capInc capEq

set_option cleanup.letToHave false in
/-- Compute the certified sample stage on a plain `RefinedEntry` using a cap-side data callback. -/
public def entryStageFromCap
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance)
    (mkCapData : ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational), 0 < baseTarget →
      EntryCapWordData entry spatial words word samples) : Nat :=
  let wordPayment := prepareEntryWord (domains := domains) entry spatial words rows primitives support
    capDepth widthScale sourceBound radBound slopeBound allowance allowancePos
  let word := Subdivision.EndpointWord.build wordPayment.stage
    Subdivision.Endpoint.first Subdivision.Endpoint.last
  let samples := prepareEntrySamples entry spatial words word
  let targets := prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
    capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos
  let capData := mkCapData word samples targets.baseTarget.val targets.baseTarget.property
  entryPaidStage entry spatial words rows paid primitives ordered assembly word samples targets capData

set_option cleanup.letToHave false in
/-- Every stage at or above `entryStageFromCap` pays the host-plus-cap increment bound on a plain `RefinedEntry`. -/
public theorem entryStageFromCap_paid
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth sampleStage : Nat) (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance)
    (mkCapData : ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational), 0 < baseTarget →
      EntryCapWordData entry spatial words word samples)
    (capEval : Nat → (Canonical → Canonical) → Canonical)
    (mkCapValid : ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational) (basePos : 0 < baseTarget),
      EntryCapWordCert entry spatial words support widthScale word samples baseTarget
        (mkCapData word samples baseTarget basePos) capEval)
    (stageGe : entryStageFromCap (domains := domains) entry spatial words rows paid primitives ordered assembly
      support capDepth widthScale sourceBound radBound slopeBound allowance allowancePos mkCapData ≤ sampleStage)
    (bounds : EntryFanBounds (domains := domains) rows models support capDepth sampleStage
      ordTol widthScale sourceBound radBound slopeBound allowance allowancePos) :
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    normSq (entry.hostReverseIncrement spatial words primitives 0 1 +
      capEval sampleStage (fun z => capPrim.value.eval z)) ≤ allowance := by
  intro capPrim
  let wordPayment := prepareEntryWord (domains := domains) entry spatial words rows primitives support
    capDepth widthScale sourceBound radBound slopeBound allowance allowancePos
  let word := Subdivision.EndpointWord.build wordPayment.stage
    Subdivision.Endpoint.first Subdivision.Endpoint.last
  let samples := prepareEntrySamples entry spatial words word
  let targets := prepareEntryFanTargets (domains := domains) entry spatial words rows primitives support
    capDepth wordPayment.stage sourceBound radBound slopeBound allowance allowancePos
  let capData := mkCapData word samples targets.baseTarget.val targets.baseTarget.property
  obtain ⟨coordInside, coordAt, validData, incEq⟩ :=
    (mkCapValid word samples targets.baseTarget.val targets.baseTarget.property).cert
  exact entryPaidStage_paid (domains := domains) entry spatial words rows paid ordTolPos
    primitives ordered assembly support capDepth sampleStage widthScale sourceBound radBound slopeBound
    allowance allowancePos wordPayment word samples targets rfl rfl capData coordInside coordAt validData
    stageGe bounds (capEval sampleStage (fun z => capPrim.value.eval z))
    (incEq sampleStage (fun z => capPrim.value.eval z))

set_option cleanup.letToHave false in
/-- Bundle `entryStageFromCap` with its payment theorem in a single opaque subtype on a plain `RefinedEntry`. -/
public def prepareEntryStageFromCap
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale sourceBound radBound slopeBound allowance : Rational)
    (allowancePos : 0 < allowance)
    (mkCapData : ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational), 0 < baseTarget →
      EntryCapWordData entry spatial words word samples)
    (capEval : Nat → (Canonical → Canonical) → Canonical)
    (mkCapValid : ∀ {wordDepth : Nat}
      (word : Subdivision.EndpointWord wordDepth Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational) (basePos : 0 < baseTarget),
      EntryCapWordCert entry spatial words support widthScale word samples baseTarget
        (mkCapData word samples baseTarget basePos) capEval) :
    { stage : Nat //
      ∀ (sampleStage : Nat), stage ≤ sampleStage →
        EntryFanBounds (domains := domains) rows models support capDepth sampleStage
          ordTol widthScale sourceBound radBound slopeBound allowance allowancePos →
        let capPrim := (support.prepareCornerPrimitive rows capDepth).1
        normSq ((entry.hostSource spatial words assembly).increment (LeafPrimitives.cornerValues primitives assembly) +
          capEval sampleStage (fun z => capPrim.value.eval z)) ≤ allowance } :=
  ⟨entryStageFromCap (domains := domains) entry spatial words rows paid primitives ordered assembly
      support capDepth widthScale sourceBound radBound slopeBound allowance allowancePos mkCapData,
    fun sampleStage stageGe bounds =>
      let capPrim := (support.prepareCornerPrimitive rows capDepth).1
      let hostEq := entry.host_reverse_increment_from_corners spatial words primitives assembly
      let raw := entryStageFromCap_paid (domains := domains) entry spatial words rows paid ordTolPos primitives ordered
        assembly support capDepth sampleStage widthScale sourceBound radBound slopeBound allowance allowancePos
        mkCapData capEval mkCapValid stageGe bounds
      (congrArg (fun h : Canonical =>
        normSq (h + capEval sampleStage (fun z => capPrim.value.eval z))) hostEq).trans_le raw⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
