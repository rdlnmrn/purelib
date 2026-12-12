module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CrossChartWedge
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.PrimitiveSubinterval.Observed
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanBound
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Single-differential per-step pullback bound along a dyadic subinterval of a `RefinedEntry` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces (CellMeshes)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
  (BranchOverlaps)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath (Polygon)
open ParameterPath.Polygon
open ParameterPath.Polygon.BoundaryCurve (RefinedEntry)
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
  (residualCoefficient readingResidualScale stepBaseAllowance stepBaseAllowance_positive stepResidual_lt)
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

section OuterFanWedgeStepScalars

/-- Half-power squared equals quarter-power. -/
public theorem half_pow_sq_ofw (d : Nat) : ((1 / 2 : Rational) ^ d) ^ 2 = (1 / 4 : Rational) ^ d := by
  induction d with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hQ : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide +kernel
    calc
      ((1 / 2 : Rational) ^ k * (1 / 2 : Rational)) ^ 2 = ((1 / 2 : Rational) ^ k) ^ 2 * (1 / 2 : Rational) ^ 2 := by
        ring1
      _ = (1 / 4 : Rational) ^ k * (1 / 4 : Rational) := by rw [ih, hQ]

/-- Monotonicity of `stepResidual_lt` for any `base ≤ stepBaseAllowance ordinaryBound target`. -/
private theorem stepResidual_le_of_base_le {ordinaryBound inverseFactor margin target base : Rational}
    {start stage : Nat} (ordinaryNonneg : 0 ≤ ordinaryBound)
    (paid : Selection (residualCoefficient ordinaryBound * readingResidualScale inverseFactor margin)
      start (target / 2))
    (reached : paid.stage ≤ stage) (hBaseLe : base ≤ stepBaseAllowance ordinaryBound target) :
    8 * ordinaryBound * (2 * (128 * inverseFactor * (quarterRadius 1 stage + quarterRadius 1 stage) ^ 2 +
      8 * (quarterRadius 1 stage + quarterRadius 1 stage) / margin) + 4 * (base + base)) ≤ target := by
  let firstTerm : Rational := 2 * (128 * inverseFactor * (quarterRadius 1 stage + quarterRadius 1 stage) ^ 2 +
      8 * (quarterRadius 1 stage + quarterRadius 1 stage) / margin)
  have hMono : 4 * (base + base) ≤
      4 * (stepBaseAllowance ordinaryBound target + stepBaseAllowance ordinaryBound target) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct hBaseLe hBaseLe) (by decide)
  have hStep := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl firstTerm) hMono)
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) ordinaryNonneg)
  exact hStep.trans (stepResidual_lt ordinaryNonneg paid reached).le

end OuterFanWedgeStepScalars

section OuterFanRefinedWedge

variable {sheets : Nat}
  {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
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
  {coordinates : Coordinates fine}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
  {ceiling : {value : Rational //
    value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current modelStart : Nat}
  {models : LeafModels coordinates sources current modelStart}

/-- Positive base-reading target paying both the linear coefficient error and the `d`-dependent residual
for both `firstRows` and `lastRows` on one `RefinedEntry`. -/
public def outerFanWedgeBaseTarget
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    (sourceBound radBound slopeBound stepScale target : Rational) (targetPos : 0 < target)
    (d : Nat) : { v : Rational // 0 < v } :=
  let ambient := domains.val.bank.ambient
  let baseBoundL := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
  let baseBoundR := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
  let sSource := max 1 sourceBound
  let sSlope := max 1 slopeBound
  let sBaseL := max 1 baseBoundL
  let sBaseR := max 1 baseBoundR
  have hSSrc : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hSSlp : (0 : Rational) < sSlope := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hSBL : (0 : Rational) < sBaseL := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have hSBR : (0 : Rational) < sBaseR := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  let res := outerFanWedgeResidTarget d stepScale target targetPos
  let bLinL := lin.val / (32 * sSource * sSlope * sBaseL)
  let bLinR := lin.val / (32 * sSource * sSlope * sBaseR)
  have hBLinL : 0 < bLinL := Field.div_pos_direct lin.property
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 32) hSSrc) hSSlp) hSBL)
  have hBLinR : 0 < bLinR := Field.div_pos_direct lin.property
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 32) hSSrc) hSSlp) hSBR)
  let bResL := stepBaseAllowance (entry.hostDensityNorm spatial words firstPrim) res.val
  let bResR := stepBaseAllowance (entry.hostDensityNorm spatial words lastPrim) res.val
  have hBResL : 0 < bResL := stepBaseAllowance_positive _ res.property
  have hBResR : 0 < bResR := stepBaseAllowance_positive _ res.property
  ⟨min (min bLinL bLinR) (min bResL bResR),
    Basic.lt_min (Basic.lt_min hBLinL hBLinR) (Basic.lt_min hBResL hBResR)⟩

/-- Four-component upper bound specification of `outerFanWedgeBaseTarget`. -/
public theorem outerFanWedgeBaseTarget_le
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    (sourceBound radBound slopeBound stepScale target : Rational) (targetPos : 0 < target)
    (d : Nat) :
    let ambient := domains.val.bank.ambient
    let baseBoundL := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
    let baseBoundR := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
    let lin := outerFanWedgeLinTarget stepScale target targetPos
    let res := outerFanWedgeResidTarget d stepScale target targetPos
    let baseT := outerFanWedgeBaseTarget (domains := domains) entry spatial words firstRows lastRows
      firstPrim lastPrim sourceBound radBound slopeBound stepScale target targetPos d
    baseT.val ≤ lin.val / (32 * max 1 sourceBound * max 1 slopeBound * max 1 baseBoundL) ∧
    baseT.val ≤ lin.val / (32 * max 1 sourceBound * max 1 slopeBound * max 1 baseBoundR) ∧
    baseT.val ≤ stepBaseAllowance (entry.hostDensityNorm spatial words firstPrim) res.val ∧
    baseT.val ≤ stepBaseAllowance (entry.hostDensityNorm spatial words lastPrim) res.val :=
  ⟨(Basic.min_le_left _ _).trans (Basic.min_le_left _ _),
   (Basic.min_le_left _ _).trans (Basic.min_le_right _ _),
   (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
   (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)⟩

set_option cleanup.letToHave false in
/-- Single-differential per-step pullback bound along one dyadic subinterval of a `RefinedEntry`. -/
public theorem refinedEntry_single_step_le
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {coeffs : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coeffs)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (prim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth d internalStage : Nat)
    (widthScale sourceBound radBound slopeBound baseTarget recTarget linVal quarticScale resVal : Rational)
    (hWidthScaleSq : widthScale ^ 2 ≤ sourceBound)
    (hBasePos : 0 < baseTarget) (hRecPos : 0 < recTarget) (hLinPos : 0 < linVal)
    (hRad : ∀ cell r s,
      let b := (((models.get cell).get r).get s).2.val.region.bound
      max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound)
    (hSlope :
      let model := support.cap.neighborhoods
      let branch := (faces.holes[hole.val]'hole.isLt).index
      let margin : Rational := (model.separation higher).margin
      normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound)
    (hCapWidth : rows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth internalStage ≤
      linVal / (8 * max 1 sourceBound))
    (hBaseLin :
      let ambient := domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (rows.val r) ambient * radBound ^ (r.val + 1))
      baseTarget ≤ linVal / (32 * max 1 sourceBound * max 1 slopeBound * max 1 baseBound))
    (hOrdLin :
      let ambient := domains.val.bank.ambient
      let varBound := rows.reciprocalVariationBound ambient radBound
      ordTol ≤ linVal / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBound))
    (hRecLin :
      let ambient := domains.val.bank.ambient
      let varBound := rows.reciprocalVariationBound ambient radBound
      recTarget ≤ linVal / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBound))
    (hBaseRes : baseTarget ≤ stepBaseAllowance (entry.hostDensityNorm spatial words prim) resVal)
    (hQuadLe : entryQuartic entry spatial words rows prim support capDepth widthScale ≤ quarticScale)
    (hInvPaid : quarterRadius 1 internalStage ≤ support.anchor.targetBudget)
    (word : Subdivision.EndpointWord d Subdivision.Endpoint.first Subdivision.Endpoint.last)
    (samples : DependentVector (fun i : Fin word.val.length =>
      (inverse : entry.FineCoordinates spatial words) ×
        entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
          (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (capData : EntryCapWordData entry spatial words word samples)
    (coordInside : ∀ st, ∀ i : Fin word.val.length,
      (support.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
        ((capData.capInput i).sample st))
    (coordAt : ∀ st, ∀ i : Fin word.val.length,
      Coordinate support.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
        ((capData.capInput i).sample st) (coordInside st i))
    (valid : EntryCapWordValid entry spatial words support widthScale word samples baseTarget
      capData coordInside coordAt)
    (hCapStageLe : capData.capStage ≤ internalStage)
    (ordinary : DependentVector (fun i : Fin word.val.length =>
      entry.HostQuery spatial words coordinates assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
    (recObs : DependentVector (fun i : Fin word.val.length =>
      entry.HostReciprocalAtClock spatial words paid prim assembly (1 - (word.get i).parameter)
        (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)
        (ordinary.get i) (capData.capInput i) 0 recTarget))
    (hRecLe : finMaxNat 0 (fun i => (recObs.get i).1.leftIndex) ≤ internalStage)
    (resSel : Selection
      (residualCoefficient (entry.hostDensityNorm spatial words prim) *
        readingResidualScale
          (16 * (support.cap.neighborhoods.inverseNeighborhood higher
              (faces.holes[hole.val]'hole.isLt).index).remainder /
            (support.cap.neighborhoods.separation higher).margin ^ 3)
          (support.cap.neighborhoods.separation higher).margin)
      0 (resVal / 2))
    (hResLe : resSel.stage ≤ internalStage)
    (r : Fin (2 ^ d)) :
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    let hLenEq := endpointWord_length_eq word
    let u (k : Fin (2 ^ d + 1)) := (capData.capInput (Fin.cast hLenEq.symm k)).sample internalStage
    let a := dyadicPoint oEnd oStart d r.castSucc
    let b := dyadicPoint oEnd oStart d r.succ
    let pO := (prim.atHost cell host).primitive.value
    normSq ((capPrim.value.eval (u r.succ) - capPrim.value.eval (u r.castSucc)) + (pO.eval a - pO.eval b)) ≤
      linVal * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + resVal := by
  intro capPrim selected globalPos cell host oStart oEnd hLenEq u a b pO
  have hEdgeLen : (Subdivision.dyadicEdges d Subdivision.Endpoint.first Subdivision.Endpoint.last).length = 2 ^ d :=
    Subdivision.dyadicEdges_length d _ _
  let edge := Fin.cast hEdgeLen.symm r
  let before := word.leftIndex edge
  let after := word.rightIndex edge
  have hBeforeEq : before = Fin.cast hLenEq.symm r.castSucc := Fin.ext rfl
  have hAfterEq : after = Fin.cast hLenEq.symm r.succ := Fin.ext rfl
  have hParamDiff : (word.get after).parameter - (word.get before).parameter = (1 / 2 : Rational) ^ d := by
    rw [hBeforeEq, hAfterEq, endpointWord_get_parameter word r.succ, endpointWord_get_parameter word r.castSucc]
    have hUnit : Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter = 1 := by decide +kernel
    rw [hUnit]
    change (0 + ((r.val + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d * 1) -
      (0 + (r.val : Rational) * (1 / 2 : Rational) ^ d * 1) = (1 / 2 : Rational) ^ d
    rw [Nat.cast_succ]; ring1
  have hStepSq : ((word.get after).parameter - (word.get before).parameter) ^ 2 = (1 / 4 : Rational) ^ d := by
    rw [hParamDiff]; exact half_pow_sq_ofw d
  have hA : entry.hostPoint fine spatial words (1 - (word.get before).parameter) = a := by
    dsimp only [a]; rw [hBeforeEq]; exact affineLine_rev_unit_endpointWord_eq_dyadicPoint oStart oEnd word r.castSucc
  have hB : entry.hostPoint fine spatial words (1 - (word.get after).parameter) = b := by
    dsimp only [b]; rw [hAfterEq]; exact affineLine_rev_unit_endpointWord_eq_dyadicPoint oStart oEnd word r.succ
  have hUBefore : (capData.capInput before).sample internalStage = u r.castSucc := by
    dsimp only [u]; rw [hBeforeEq]
  have hUAfter : (capData.capInput after).sample internalStage = u r.succ := by
    dsimp only [u]; rw [hAfterEq]
  let pos := Coordinates.hostPosition (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    coordinates cell host
  let savedModel := (((models.get cell).get pos.1).get pos.2.1).2.val
  let payment := paid.get cell pos
  have radBounds : 0 ≤ max (1 + 4 / savedModel.region.bound) (payment.lower / 4)⁻¹ ∧
      max (1 + 4 / savedModel.region.bound) (payment.lower / 4)⁻¹ ≤ radBound :=
    radius_bound_of_eq savedModel.region.positive rfl payment.1.property.1 (hRad cell pos.1 pos.2.1)
  have radNonneg : 0 ≤ radBound := radBounds.1.trans radBounds.2
  have hEndsInside := Coordinates.LeafModels.host_ends_inside
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := coordinates)
    models ordered cell host
  have hInsideBefore := Box.contains_line hEndsInside.1 hEndsInside.2
    (EdgeBank.Entry.orientedTime_inside true (word.get before).inside)
  have floorPos : 0 < payment.lower / 4 := Field.div_pos_direct payment.1.property.2 (by decide)
  have hSlopeBefore : normSq ((coordAt internalStage before).paidSlope.sample internalStage) ≤ slopeBound :=
    (branch_paidSlope_normSq_le (higher := higher) (coordAt internalStage before) internalStage).trans hSlope
  let obsBefore := recObs.get before
  let mixed := prim.atHost cell host
  have modelUpper : normSq (mixed.model.value.eval _) ≤ radBound :=
    (BoundaryPrimitive.model_normSq_le mixed hInsideBefore).trans ((Basic.le_max_left _ _).trans radBounds.2)
  let reboundBefore : entry.HostReciprocalAtClock spatial words paid prim assembly
      (1 - (word.get before).parameter) (EdgeBank.Entry.orientedTime_inside true (word.get before).inside)
      (ordinary.get before) (capData.capInput before) 0 recTarget :=
    ⟨obsBefore.1, obsBefore.2.1, ⟨radBound, radNonneg, modelUpper, fun st ge =>
      ⟨(obsBefore.2.2.property.2.2 st ge).1,
        (Gaussian.Norm.Reciprocal.normSq_le floorPos (obsBefore.2.2.property.2.2 st ge).1).trans
          ((Basic.le_max_right _ _).trans radBounds.2),
        (obsBefore.2.2.property.2.2 st ge).2.2⟩⟩⟩
  have hAfterRec : reboundBefore.1.leftIndex ≤ internalStage :=
    (le_finMaxNat 0 (fun i => (recObs.get i).1.leftIndex) before).trans hRecLe
  have hMeasured := entry.host_observed_signed_increment_le_of_step spatial words paid prim ordered assembly
    (word.get before).inside (word.get after).inside support
    (valid.capInside internalStage before).1 (valid.capInside internalStage after).1
    (coordAt internalStage before) (coordAt internalStage after)
    (valid.capInside internalStage before).2 (2 * capDepth) capDepth hInvPaid capPrim
    (ordinary.get before) reboundBefore hAfterRec
    (valid.spans internalStage hCapStageLe edge)
    (valid.baseReading internalStage hCapStageLe before) (valid.baseReading internalStage hCapStageLe after)
  let ambient := domains.val.bank.ambient
  have hLin : 4 * (rows.polynomialDensityError support.anchor support.cap.box
        (2 * capDepth) capDepth internalStage +
        Cap.FixedSlopeSupport.ordinaryTangentCoefficientError rows ambient radBound baseTarget
          (2 * (ordTol + recTarget)) ((coordAt internalStage before).paidSlope.sample internalStage)) *
        widthScale ^ 2 ≤ linVal :=
    outerFan_quadratic_le_of_bounds hLinPos
      (baseSlope_nonneg rows ambient radNonneg)
      (rows.reciprocalVariationBound_nonnegative ambient radBound radNonneg)
      (normSq_nonneg _) (Arithmetic.sq_nonneg_direct widthScale)
      ordTolPos hRecPos hBasePos
      (Basic.le_refl _) (Basic.le_refl _) hSlopeBefore hWidthScaleSq
      hCapWidth hBaseLin hOrdLin hRecLin
  have hQuad := (entryQuartic_ge entry spatial words rows prim support capDepth widthScale).trans hQuadLe
  have hRes := stepResidual_le_of_base_le (entry.hostDensityNorm_nonnegative spatial words prim ordered)
    resSel hResLe hBaseRes
  have hLhsEq :
      (capPrim.value.eval ((capData.capInput after).sample internalStage) -
        capPrim.value.eval ((capData.capInput before).sample internalStage)) +
      entry.hostReverseIncrement spatial words prim (word.get before).parameter (word.get after).parameter =
      (capPrim.value.eval (u r.succ) - capPrim.value.eval (u r.castSucc)) + (pO.eval a - pO.eval b) := by
    rw [hUBefore, hUAfter]; unfold RefinedEntry.hostReverseIncrement; rw [hA, hB]; rfl
  rw [← hLhsEq]
  refine hMeasured.trans ?_
  rw [hStepSq]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hLin
        (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hQuad (Arithmetic.sq_nonneg_direct _)))
    hRes

end OuterFanRefinedWedge

end Purelib.Curves.Superelliptic.Periods.HigherDegree
