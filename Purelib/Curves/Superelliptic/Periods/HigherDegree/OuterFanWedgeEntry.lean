module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanBound
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeStep
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Increment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Pure `RefinedEntry` cross-chart dyadic wedge bound for outer-fan contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicEdgeWedge)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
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

section OuterFanWedgeScalars

/-- Pure-rational associativity helper factored outside heavy telescopes. -/
private theorem mul_assoc_ofw (a b c : Rational) : a * (b * c) = (a * b) * c := by ring1

/-- Pure-rational helper `(2 * x) / 2 = x` factored outside heavy telescopes. -/
private theorem two_mul_div_two_ofw (x : Rational) : (2 * x) / 2 = x := by
  have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne (2 * x) 2 (by decide : (2 : Rational) ≠ 0)
  exact Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0) (h2.trans (by ring1))

/-- Pure-rational zero-gap helper factored outside heavy telescopes. -/
private theorem zero_gap_ofw (x y z : Canonical) : normSq ((y - x) - (y - x)) ≤ 0 * normSq z := by
  have hZ : (y - x) - (y - x) = 0 := by ring1
  rw [hZ, normSq_zero]
  exact (by ring1 : (0 : Rational) = 0 * normSq z).le

/-- Pure-rational zero-epsilon payment helper factored outside heavy telescopes. -/
private theorem zero_eps_paid_ofw (m c target : Rational) (targetPos : 0 < target) :
    384 * m * 0 * c ^ 2 ≤ target / 18 :=
  (by ring1 : 384 * m * 0 * c ^ 2 = 0).trans_le
    (Field.div_pos_direct targetPos (by decide +kernel : (0 : Rational) < 18)).le

end OuterFanWedgeScalars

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

/-- Stage-dependent dyadic depth paying one `RefinedEntry` outer-fan contact wedge. -/
public def refinedEntryWedgeDepth
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (widthScale uStepScale stepScale target : Rational)
    (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target) : Nat :=
  let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
  let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
  let qL := entryQuartic entry spatial words firstRows firstPrim support capDepth widthScale
  let qR := entryQuartic entry spatial words lastRows lastPrim support capDepth widthScale
  let quarticScale := max 0 (max qL qR)
  have hQNonneg : 0 ≤ quarticScale := Basic.le_max_left 0 _
  crossChartDepth support.cap.box
    (firstRows.polynomialDensity support.anchor branchSource.neighborhoods.sheetsPositive (2 * capDepth) capDepth)
    (lastRows.polynomialDensity support.anchor branchSource.neighborhoods.sheetsPositive (2 * capDepth) capDepth)
    capPrimL.remainderBound capPrimR.remainderBound
    uStepScale stepScale quarticScale target stepScaleNonneg hQNonneg targetPos

set_option cleanup.letToHave false in
/-- Cross-chart dyadic wedge defect bound on a single plain `RefinedEntry` at any depth
`d ≥ refinedEntryWedgeDepth`. -/
public theorem refinedEntry_outerFan_dyadic_defect_le
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models paid.stage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth sampleStage : Nat)
    (widthScale M_cap sourceBound radBound slopeBound stepScale target : Rational)
    (mNonneg : 0 ≤ M_cap) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (d : Nat)
    (hD : refinedEntryWedgeDepth entry spatial words firstRows lastRows firstPrim lastPrim support
      capDepth widthScale sourceBound stepScale target stepScaleNonneg targetPos ≤ d)
    (hWidthScaleSq : widthScale ^ 2 ≤ sourceBound)
    (hCapStep : M_cap * sourceBound ≤ stepScale)
    (hOrdStep : ∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale)
    (hRad : ∀ cell r s,
      let b := (((models.get cell).get r).get s).2.val.region.bound
      max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound)
    (hSlope :
      let model := support.cap.neighborhoods
      let branch := (faces.holes[hole.val]'hole.isLt).index
      let margin : Rational := (model.separation higher).margin
      normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound)
    (hOrdL :
      let ambient := domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
      let varBound := firstRows.reciprocalVariationBound ambient radBound
      let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
      ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
        (Arithmetic.mul_pos_direct (by decide) (outerFanWedgeLinTarget stepScale target targetPos).property) 0).ordTol)
    (hOrdR :
      let ambient := domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
      let varBound := lastRows.reciprocalVariationBound ambient radBound
      let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
      ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
        (Arithmetic.mul_pos_direct (by decide) (outerFanWedgeLinTarget stepScale target targetPos).property) 0).ordTol)
    (hCapWidthL : ∀ st, capDepth ≤ st →
      firstRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound))
    (hCapWidthR : ∀ st, capDepth ≤ st →
      lastRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound))
    (lipL : ∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
      normSq ((support.prepareCornerPrimitive firstRows capDepth).1.value.eval b -
        (support.prepareCornerPrimitive firstRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a))
    (lipR : ∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
      normSq ((support.prepareCornerPrimitive lastRows capDepth).1.value.eval b -
        (support.prepareCornerPrimitive lastRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a))
    {tStart tEnd : Canonical}
    (tStartIn : support.cap.box.Contains tStart) (tEndIn : support.cap.box.Contains tEnd)
    (startStream finishStream : GeometricApproximation)
    (hStartSample : tStart = startStream.sample sampleStage)
    (hFinishSample : tEnd = finishStream.sample sampleStage)
    (hStartGap : quarterRadius startStream.errorScale sampleStage ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val)
    (hFinishGap : quarterRadius finishStream.errorScale sampleStage ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val)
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
    (valid : EntryCapWordValid entry spatial words support widthScale word samples
      (outerFanWedgeBaseTarget (domains := domains) entry spatial words firstRows lastRows firstPrim lastPrim
        sourceBound radBound slopeBound stepScale target targetPos d).val
      capData coordInside coordAt)
    (hEndMatch : ∀ st,
      (capData.capInput word.first).sample st = startStream.sample st ∧
      (capData.capInput word.last).sample st = finishStream.sample st) :
    let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
    let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    let pairS (z : Canonical) : PrimitivePoint := ⟨capPrimL.value.eval z, capPrimR.value.eval z⟩
    let pairO (z : Canonical) : PrimitivePoint :=
      ⟨(firstPrim.atHost cell host).primitive.value.eval z, (lastPrim.atHost cell host).primitive.value.eval z⟩
    normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target := by
  intro capPrimL capPrimR selected globalPos cell host oStart oEnd pairS pairO
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  let res := outerFanWedgeResidTarget d stepScale target targetPos
  let ambient := domains.val.bank.ambient
  let baseBoundL := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
  let baseBoundR := ((sheets - 1 : Nat) : Rational) *
    sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
  let varBoundL := firstRows.reciprocalVariationBound ambient radBound
  let varBoundR := lastRows.reciprocalVariationBound ambient radBound
  have hTwoLinPos : 0 < 2 * lin.val := Arithmetic.mul_pos_direct (by decide) lin.property
  let reqL := requirementsOfScalars sourceBound radBound slopeBound baseBoundL varBoundL (2 * lin.val) hTwoLinPos 0
  let reqR := requirementsOfScalars sourceBound radBound slopeBound baseBoundR varBoundR (2 * lin.val) hTwoLinPos 0
  let recTarget := min reqL.recTarget reqR.recTarget
  have hRecPos : 0 < recTarget := Basic.lt_min reqL.recTargetPos reqR.recTargetPos
  let ordinary := prepareEntryOrdinary (coordinates := coordinates) entry spatial words assembly word
  let recObsL := prepareEntryReciprocals entry spatial words firstRows paid firstPrim ordered assembly
    word ordinary samples capData recTarget hRecPos
  let recObsR := prepareEntryReciprocals entry spatial words lastRows paid lastPrim ordered assembly
    word ordinary samples capData recTarget hRecPos
  let model := support.cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let margin : Rational := (model.separation higher).margin
  let inverseFactor : Rational := 16 * (model.inverseNeighborhood higher branch).remainder / margin ^ 3
  let scaleRes := readingResidualScale inverseFactor margin
  have hScaleResNonneg : 0 ≤ scaleRes := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  let resCoeffL := residualCoefficient (entry.hostDensityNorm spatial words firstPrim)
  let resCoeffR := residualCoefficient (entry.hostDensityNorm spatial words lastPrim)
  have hResCoeffLNonneg : 0 ≤ resCoeffL := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  have hResCoeffRNonneg : 0 ≤ resCoeffR := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  let resSelL := Selection.build (resCoeffL * scaleRes)
    (Arithmetic.mul_nonneg_direct hResCoeffLNonneg hScaleResNonneg) 0 (res.val / 2)
    (Field.div_pos_direct res.property (by decide))
  let resSelR := Selection.build (resCoeffR * scaleRes)
    (Arithmetic.mul_nonneg_direct hResCoeffRNonneg hScaleResNonneg) 0 (res.val / 2)
    (Field.div_pos_direct res.property (by decide))
  let recStageL := finMaxNat 0 fun i => (recObsL.get i).1.leftIndex
  let recStageR := finMaxNat 0 fun i => (recObsR.get i).1.leftIndex
  let internalStage : Nat :=
    max (max sampleStage (max capDepth support.anchor.stage))
      (max capData.capStage (max (max recStageL recStageR) (max resSelL.stage resSelR.stage)))
  have hSampleLe : sampleStage ≤ internalStage :=
    (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _)
  have hCapDepthLe : capDepth ≤ internalStage :=
    ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)).trans (Nat.Order.le_max_left _ _)
  have hAnchorLe : support.anchor.stage ≤ internalStage :=
    ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)).trans (Nat.Order.le_max_left _ _)
  have hCapStageLe : capData.capStage ≤ internalStage :=
    (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)
  have hRecLLe : recStageL ≤ internalStage :=
    ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _)).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))
  have hRecRLe : recStageR ≤ internalStage :=
    ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_left _ _)).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))
  have hResLLe : resSelL.stage ≤ internalStage :=
    ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))
  have hResRLe : resSelR.stage ≤ internalStage :=
    ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))
  have hLenEq : word.val.length = 2 ^ d + 1 := endpointWord_length_eq word
  let u (k : Fin (2 ^ d + 1)) : Canonical :=
    (capData.capInput (Fin.cast hLenEq.symm k)).sample internalStage
  let qL := entryQuartic entry spatial words firstRows firstPrim support capDepth widthScale
  let qR := entryQuartic entry spatial words lastRows lastPrim support capDepth widthScale
  let quarticScale := max 0 (max qL qR)
  have hQNonneg : 0 ≤ quarticScale := Basic.le_max_left 0 _
  have hUIn : ∀ k, support.cap.box.Contains (u k) := fun k =>
    (valid.capInside internalStage (Fin.cast hLenEq.symm k)).1
  have hUStep : ∀ r : Fin (2 ^ d), normSq (u r.succ - u r.castSucc) ≤ sourceBound * (1 / 4 : Rational) ^ d := by
    intro r
    have hEdgeLen : (Subdivision.dyadicEdges d Subdivision.Endpoint.first Subdivision.Endpoint.last).length = 2 ^ d :=
      Subdivision.dyadicEdges_length d _ _
    let edge := Fin.cast hEdgeLen.symm r
    have hSpan := valid.spans internalStage hCapStageLe edge
    have hLeftEq : word.leftIndex edge = Fin.cast hLenEq.symm r.castSucc := Fin.ext rfl
    have hRightEq : word.rightIndex edge = Fin.cast hLenEq.symm r.succ := Fin.ext rfl
    have hParamDiff : (word.get (word.rightIndex edge)).parameter - (word.get (word.leftIndex edge)).parameter =
        (1 / 2 : Rational) ^ d := by
      rw [hLeftEq, hRightEq, endpointWord_get_parameter word r.succ, endpointWord_get_parameter word r.castSucc]
      have hUnit : Subdivision.Endpoint.last.parameter - Subdivision.Endpoint.first.parameter = 1 := by decide +kernel
      rw [hUnit]
      change (0 + ((r.val + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ d * 1) -
        (0 + (r.val : Rational) * (1 / 2 : Rational) ^ d * 1) = (1 / 2 : Rational) ^ d
      rw [Nat.cast_succ]; ring1
    have hSpanRw : normSq (u r.succ - u r.castSucc) ≤ (widthScale * (1 / 2 : Rational) ^ d) ^ 2 := by
      dsimp only [u]
      rw [← hLeftEq, ← hRightEq]
      exact hSpan.trans_eq (congrArg (fun x => (widthScale * x) ^ 2) hParamDiff)
    have hExpand : (widthScale * (1 / 2 : Rational) ^ d) ^ 2 = widthScale ^ 2 * (1 / 4 : Rational) ^ d := by
      rw [← half_pow_sq_ofw d]; ring1
    exact (hSpanRw.trans_eq hExpand).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hWidthScaleSq (Arithmetic.pow_nonneg_direct (by decide) d))
  have hUValStep : ∀ r : Fin (2 ^ d),
      normSq (capPrimL.value.eval (u r.succ) - capPrimL.value.eval (u r.castSucc)) ≤
        stepScale * (1 / 4 : Rational) ^ d ∧
      normSq (capPrimR.value.eval (u r.succ) - capPrimR.value.eval (u r.castSucc)) ≤
        stepScale * (1 / 4 : Rational) ^ d := fun r => by
    have h1 := (lipL (hUIn r.castSucc) (hUIn r.succ)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (hUStep r) mNonneg)
    have h2 := (lipR (hUIn r.castSucc) (hUIn r.succ)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (hUStep r) mNonneg)
    have hMul := Arithmetic.mul_le_mul_of_nonneg_right_direct hCapStep
      (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d)
    exact ⟨(h1.trans_eq (mul_assoc_ofw _ _ _)).trans hMul, (h2.trans_eq (mul_assoc_ofw _ _ _)).trans hMul⟩
  have hEndsInside := Coordinates.LeafModels.host_ends_inside
    (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) (refined := fine) (coordinates := coordinates)
    models ordered cell host
  let pos := Coordinates.hostPosition (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    coordinates cell host
  let savedModel := (((models.get cell).get pos.1).get pos.2.1).2.val
  let boxO := savedModel.aligned.domain.2.val
  let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
  have hOValStep : ∀ r : Fin (2 ^ d),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      normSq ((pairO b).left - (pairO a).left) ≤ stepScale * (1 / 4 : Rational) ^ d ∧
      normSq ((pairO b).right - (pairO a).right) ≤ stepScale * (1 / 4 : Rational) ^ d := fun r => by
    intro a b
    have haIn : boxO.Contains a := dyadicPoint_in_box hEndsInside.2 hEndsInside.1 d r.castSucc
    have hbIn : boxO.Contains b := dyadicPoint_in_box hEndsInside.2 hEndsInside.1 d r.succ
    have hDist : normSq (b - a) ≤ boxO.diagonalSq * (1 / 4 : Rational) ^ d := by
      dsimp only [a, b]
      rw [dyadicPoint_step_normSq oEnd oStart d r, quarterRadius_eq_mul_pow]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct
        (boxO.normSq_sub_le_diagonalSq hEndsInside.1 hEndsInside.2) (Arithmetic.pow_nonneg_direct (by decide) d)
    have hVL := (firstPrim.atHost cell host).increment_quadrance_le bnds haIn hbIn
    have hVR := (lastPrim.atHost cell host).increment_quadrance_le bnds haIn hbIn
    have hCeilLNonneg : 0 ≤ 2 * BoundaryPrimitive.valueCeiling
        (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows boxO bnds.inverseUpper :=
      Arithmetic.mul_nonneg_direct (by decide) ((normSq_nonneg _).trans
        ((firstPrim.atHost cell host).value_le bnds a haIn))
    have hCeilRNonneg : 0 ≤ 2 * BoundaryPrimitive.valueCeiling
        (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows boxO bnds.inverseUpper :=
      Arithmetic.mul_nonneg_direct (by decide) ((normSq_nonneg _).trans
        ((lastPrim.atHost cell host).value_le bnds a haIn))
    refine ⟨?_, ?_⟩
    · exact ((hVL.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hDist hCeilLNonneg)).trans_eq
        (mul_assoc_ofw _ _ _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (hOrdStep cell pos.1 pos.2.1).1
          (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d))
    · exact ((hVR.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hDist hCeilRNonneg)).trans_eq
        (mul_assoc_ofw _ _ _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (hOrdStep cell pos.1 pos.2.1).2
          (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) d))
  -- Endpoint gap payments
  have hStartGapSq : normSq (tStart - u 0) ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val := by
    have hFirstIdx : Fin.cast hLenEq.symm (0 : Fin (2 ^ d + 1)) = word.first := Fin.ext rfl
    have hU0 : u 0 = startStream.sample internalStage := by
      dsimp only [u]; rw [hFirstIdx]; exact (hEndMatch internalStage).1
    rw [hStartSample, hU0, normSq_sub_symm]
    exact (startStream.later_close hSampleLe).trans hStartGap
  have hFinishGapSq : normSq (tEnd - u (Fin.last (2 ^ d))) ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val := by
    have hLastIdx : Fin.cast hLenEq.symm (Fin.last (2 ^ d)) = word.last :=
      Fin.ext (by change 2 ^ d = word.val.length - 1; rw [hLenEq]; rfl)
    have hUL : u (Fin.last (2 ^ d)) = finishStream.sample internalStage := by
      dsimp only [u]; rw [hLastIdx]; exact (hEndMatch internalStage).2
    rw [hFinishSample, hUL, normSq_sub_symm]
    exact (finishStream.later_close hSampleLe).trans hFinishGap
  have hEndStartPaid := (outerFanEndGapTarget_paid support.cap.box.diagonalSq_nonneg targetPos
    (normSq_nonneg _) hStartGapSq).1
  have hEndFinishPaid := (outerFanEndGapTarget_paid support.cap.box.diagonalSq_nonneg targetPos
    (normSq_nonneg _) hFinishGapSq).2
  -- Per-step signed pullback comparison via `refinedEntry_single_step_le`
  have hInvPaid : quarterRadius 1 internalStage ≤ support.anchor.targetBudget :=
    (quarterRadius_antitone (by decide) hAnchorLe).trans support.anchor.paid
  let baseT := outerFanWedgeBaseTarget (domains := domains) entry spatial words firstRows lastRows
    firstPrim lastPrim sourceBound radBound slopeBound stepScale target targetPos d
  have hTwoLinHalf : (2 * lin.val) / 2 = lin.val := two_mul_div_two_ofw lin.val
  have hOrdL' : ordTol ≤ lin.val / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBoundL) := by
    have hE := hOrdL; unfold requirementsOfScalars at hE; dsimp only at hE; rwa [hTwoLinHalf] at hE
  have hOrdR' : ordTol ≤ lin.val / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBoundR) := by
    have hE := hOrdR; unfold requirementsOfScalars at hE; dsimp only at hE; rwa [hTwoLinHalf] at hE
  have hRecL' : recTarget ≤ lin.val / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBoundL) := by
    have hLe : recTarget ≤ reqL.recTarget := Basic.min_le_left _ _
    unfold reqL requirementsOfScalars at hLe; dsimp only at hLe; rwa [hTwoLinHalf] at hLe
  have hRecR' : recTarget ≤ lin.val / (128 * max 1 sourceBound * max 1 slopeBound * max 1 varBoundR) := by
    have hLe : recTarget ≤ reqR.recTarget := Basic.min_le_right _ _
    unfold reqR requirementsOfScalars at hLe; dsimp only at hLe; rwa [hTwoLinHalf] at hLe
  have hBaseBounds := outerFanWedgeBaseTarget_le (domains := domains) entry spatial words firstRows lastRows
    firstPrim lastPrim sourceBound radBound slopeBound stepScale target targetPos d
  have hBaseLinL : baseT.val ≤ lin.val / (32 * max 1 sourceBound * max 1 slopeBound * max 1 baseBoundL) :=
    hBaseBounds.1
  have hBaseLinR : baseT.val ≤ lin.val / (32 * max 1 sourceBound * max 1 slopeBound * max 1 baseBoundR) :=
    hBaseBounds.2.1
  have hBaseResL : baseT.val ≤ stepBaseAllowance (entry.hostDensityNorm spatial words firstPrim) res.val :=
    hBaseBounds.2.2.1
  have hBaseResR : baseT.val ≤ stepBaseAllowance (entry.hostDensityNorm spatial words lastPrim) res.val :=
    hBaseBounds.2.2.2
  have hIncDiff : ∀ r : Fin (2 ^ d),
      let a := dyadicPoint oEnd oStart d r.castSucc
      let b := dyadicPoint oEnd oStart d r.succ
      let diffB := lin.val * (1 / 4 : Rational) ^ d + quarticScale * ((1 / 4 : Rational) ^ d) ^ 2 + res.val
      normSq ((capPrimL.value.eval (u r.succ) - capPrimL.value.eval (u r.castSucc)) +
        ((pairO a).left - (pairO b).left)) ≤ diffB ∧
      normSq ((capPrimR.value.eval (u r.succ) - capPrimR.value.eval (u r.castSucc)) +
        ((pairO a).right - (pairO b).right)) ≤ diffB := fun r =>
    ⟨refinedEntry_single_step_le entry spatial words firstRows paid ordTolPos firstPrim ordered assembly
        support capDepth d internalStage widthScale sourceBound radBound slopeBound baseT.val recTarget
        lin.val quarticScale res.val hWidthScaleSq baseT.property hRecPos lin.property hRad hSlope
        (hCapWidthL internalStage hCapDepthLe) hBaseLinL hOrdL' hRecL' hBaseResL
        ((Basic.le_max_left _ _).trans (Basic.le_max_right 0 _)) hInvPaid
        word samples capData coordInside coordAt valid hCapStageLe ordinary recObsL hRecLLe resSelL hResLLe r,
     refinedEntry_single_step_le entry spatial words lastRows paid ordTolPos lastPrim ordered assembly
        support capDepth d internalStage widthScale sourceBound radBound slopeBound baseT.val recTarget
        lin.val quarticScale res.val hWidthScaleSq baseT.property hRecPos lin.property hRad hSlope
        (hCapWidthR internalStage hCapDepthLe) hBaseLinR hOrdR' hRecR' hBaseResR
        ((Basic.le_max_right _ _).trans (Basic.le_max_right 0 _)) hInvPaid
        word samples capData coordInside coordAt valid hCapStageLe ordinary recObsR hRecRLe resSelR hResRLe r⟩
  -- Combine via `crossChart_dyadic_defect_le` with `eps = 0`!
  have hZeroGap (p : Canonical → Canonical) :
      ∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
        normSq ((p b - p a) - (p b - p a)) ≤ 0 * normSq (b - a) := fun {a b} _ _ =>
    zero_gap_ofw (p a) (p b) (b - a)
  have hEpsPaid :
      let cellScale : Rational := 8 * (max sourceBound support.cap.box.diagonalSq + support.cap.box.diagonalSq)
      384 * M_cap * 0 * cellScale ^ 2 ≤ target / 18 :=
    zero_eps_paid_ofw M_cap _ target targetPos
  exact crossChart_dyadic_defect_le capPrimL capPrimR capPrimL.value.eval capPrimR.value.eval pairO
    mNonneg (Basic.le_refl 0) stepScaleNonneg lin.property.le hQNonneg res.property.le targetPos
    lipL lipR lipL lipR (hZeroGap capPrimL.value.eval) (hZeroGap capPrimR.value.eval)
    tStartIn tEndIn hD u hUIn hUStep hUValStep hOValStep hIncDiff
    hEpsPaid hEndStartPaid hEndFinishPaid
    (outerFanWedgeLinTarget_paid targetPos)
    (outerFanWedgeResidTarget_paid d targetPos)

set_option cleanup.letToHave false in
/-- Opaque proposition expressing the outer-fan cross-chart dyadic wedge defect bound on a `RefinedEntry`. -/
public def refinedEntry_outerFan_defectBound
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (tStart tEnd : Canonical) (d : Nat) (target : Rational) : Prop :=
  let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
  let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
  let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
  let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let cell := (boundary.occurrence selected.source.position).face
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
  let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
  let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
  let pairS (z : Canonical) : PrimitivePoint := ⟨capPrimL.value.eval z, capPrimR.value.eval z⟩
  let pairO (z : Canonical) : PrimitivePoint :=
    ⟨(firstPrim.atHost cell host).primitive.value.eval z, (lastPrim.atHost cell host).primitive.value.eval z⟩
  normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
    dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target

set_option cleanup.letToHave false in
/-- Unpack `refinedEntry_outerFan_defectBound` into the explicit `normSq (dyadicEdgeWedge ...)` inequality. -/
public theorem refinedEntry_outerFan_defectBound_unpack
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordStage : Nat}
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordStage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordStage)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth : Nat) (tStart tEnd : Canonical) (d : Nat) (target : Rational)
    (h : refinedEntry_outerFan_defectBound (domains := domains) entry spatial words firstRows lastRows
      firstPrim lastPrim support capDepth tStart tEnd d target) :
    let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
    let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
    let selected := words.get (BoundaryCurve.row polygon entry.parent.index)
    let globalPos := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let cell := (boundary.occurrence selected.source.position).face
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm globalPos)
    let oStart := (fine.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (fine.mesh cell).vertices.coordinate host.edge.finish
    let pairS (z : Canonical) : PrimitivePoint := ⟨capPrimL.value.eval z, capPrimR.value.eval z⟩
    let pairO (z : Canonical) : PrimitivePoint :=
      ⟨(firstPrim.atHost cell host).primitive.value.eval z, (lastPrim.atHost cell host).primitive.value.eval z⟩
    normSq (dyadicEdgeWedge (fun z => (pairS z).sub (pairS tStart)) tStart tEnd d +
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d) ≤ target :=
  h

set_option cleanup.letToHave false in
/-- Existential-depth callback wrapper for `refinedEntry_outerFan_dyadic_defect_le`, keeping
`PreparedCap` callers completely free of internal word/sample/target unfolding. -/
public theorem refinedEntry_outerFan_exists_depth_from_cap
    (entry : RefinedEntry polygon (common - path.sampling.depth) commonSaved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models paid.stage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models paid.stage)
    (ordered : sources.depth ≤ cells.depth + common)
    (assembly : Incidence meshes)
    {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
    (support : branchSource.FixedSlopeSupport higher)
    (capDepth sampleStage : Nat)
    (widthScale M_cap sourceBound radBound slopeBound stepScale target : Rational)
    (mNonneg : 0 ≤ M_cap) (stepScaleNonneg : 0 ≤ stepScale) (targetPos : 0 < target)
    (hWidthScaleSq : widthScale ^ 2 ≤ sourceBound)
    (hCapStep : M_cap * sourceBound ≤ stepScale)
    (hOrdStep : ∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale)
    (hRad : ∀ cell r s,
      let b := (((models.get cell).get r).get s).2.val.region.bound
      max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound)
    (hSlope :
      let model := support.cap.neighborhoods
      let branch := (faces.holes[hole.val]'hole.isLt).index
      let margin : Rational := (model.separation higher).margin
      normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤ slopeBound)
    (hOrdL :
      let ambient := domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
      let varBound := firstRows.reciprocalVariationBound ambient radBound
      let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
      ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
        (Arithmetic.mul_pos_direct (by decide) (outerFanWedgeLinTarget stepScale target targetPos).property) 0).ordTol)
    (hOrdR :
      let ambient := domains.val.bank.ambient
      let baseBound := ((sheets - 1 : Nat) : Rational) *
        sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
      let varBound := lastRows.reciprocalVariationBound ambient radBound
      let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
      ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
        (Arithmetic.mul_pos_direct (by decide) (outerFanWedgeLinTarget stepScale target targetPos).property) 0).ordTol)
    (hCapWidthL : ∀ st, capDepth ≤ st →
      firstRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound))
    (hCapWidthR : ∀ st, capDepth ≤ st →
      lastRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound))
    (lipL : ∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
      normSq ((support.prepareCornerPrimitive firstRows capDepth).1.value.eval b -
        (support.prepareCornerPrimitive firstRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a))
    (lipR : ∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
      normSq ((support.prepareCornerPrimitive lastRows capDepth).1.value.eval b -
        (support.prepareCornerPrimitive lastRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a))
    {tStart tEnd : Canonical}
    (tStartIn : support.cap.box.Contains tStart) (tEndIn : support.cap.box.Contains tEnd)
    (startStream finishStream : GeometricApproximation)
    (hStartSample : tStart = startStream.sample sampleStage)
    (hFinishSample : tEnd = finishStream.sample sampleStage)
    (hStartGap : quarterRadius startStream.errorScale sampleStage ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val)
    (hFinishGap : quarterRadius finishStream.errorScale sampleStage ≤
      (outerFanEndGapTarget M_cap support.cap.box.diagonalSq target targetPos).val)
    (buildCapData : ∀ {wd : Nat}
      (word : Subdivision.EndpointWord wd Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational) (_basePos : 0 < baseTarget),
      EntryCapWordData entry spatial words word samples)
    (capEval : Nat → (Canonical → Canonical) → Canonical)
    (capCert : ∀ {wd : Nat}
      (word : Subdivision.EndpointWord wd Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational) (basePos : 0 < baseTarget),
      EntryCapWordCert entry spatial words support widthScale word samples baseTarget
        (buildCapData word samples baseTarget basePos) capEval)
    (capEnd : ∀ {wd : Nat}
      (word : Subdivision.EndpointWord wd Subdivision.Endpoint.first Subdivision.Endpoint.last)
      (samples : DependentVector (fun i : Fin word.val.length =>
        (inverse : entry.FineCoordinates spatial words) ×
          entry.FineSamples spatial words inverse (1 - (word.get i).parameter)
            (EdgeBank.Entry.orientedTime_inside true (word.get i).inside)))
      (baseTarget : Rational) (basePos : 0 < baseTarget) (st : Nat),
      ((buildCapData word samples baseTarget basePos).capInput word.first).sample st = startStream.sample st ∧
      ((buildCapData word samples baseTarget basePos).capInput word.last).sample st = finishStream.sample st) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      refinedEntry_outerFan_defectBound (domains := domains) entry spatial words firstRows lastRows
        firstPrim lastPrim support capDepth tStart tEnd d target := by
  let d0 := refinedEntryWedgeDepth entry spatial words firstRows lastRows firstPrim lastPrim support
    capDepth widthScale sourceBound stepScale target stepScaleNonneg targetPos
  refine ⟨d0, fun d hD => ?_⟩
  let word := Subdivision.EndpointWord.build d Subdivision.Endpoint.first Subdivision.Endpoint.last
  let samples := prepareEntrySamples entry spatial words word
  let baseT := outerFanWedgeBaseTarget (domains := domains) entry spatial words firstRows lastRows
    firstPrim lastPrim sourceBound radBound slopeBound stepScale target targetPos d
  let capData := buildCapData word samples baseT.val baseT.property
  rcases (capCert word samples baseT.val baseT.property).cert with ⟨coordInside, coordAt, hValid, _⟩
  exact refinedEntry_outerFan_dyadic_defect_le entry spatial words firstRows lastRows paid ordTolPos
    firstPrim lastPrim ordered assembly support capDepth sampleStage widthScale M_cap
    sourceBound radBound slopeBound stepScale target mNonneg stepScaleNonneg targetPos d hD
    hWidthScaleSq hCapStep hOrdStep hRad hSlope hOrdL hOrdR hCapWidthL hCapWidthR lipL lipR
    tStartIn tEndIn startStream finishStream hStartSample hFinishSample hStartGap hFinishGap
    word samples capData coordInside coordAt hValid (capEnd word samples baseT.val baseT.property)

end OuterFanRefinedWedge

end Purelib.Curves.Superelliptic.Periods.HigherDegree
