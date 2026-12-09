module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeEndStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeDefect
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapData
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapDataValid

/-! # Single-cap outer-fan existential dyadic wedge depth -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open BranchGrid.Framed (ChartDomains)
open BranchGrid.PuncturedFaces (CellMeshes)
open BranchGrid.PuncturedFaces.CellMeshes
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors Retains VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
  (BranchOverlaps)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar (SeparatedBalancedPreparation)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (AnnularQuery FaceQuery PreparedCap PreparedCapAt)
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

attribute [local irreducible]
  SeparatedBalancedPreparation.localPreparation
  PreparedCapAt.triangles
  PreparedCapAt.indexed
  PreparedCapAt.annularIndex
  PreparedCapAt.subdivisionTail
  FaceQuery
  FaceQuery.CornerBank
  FaceQuery.chartParameter
  LeafPrimitives
  LeafRefinements
  prepareOuterFanCapData

/-- Zero-binder unit-interval proof for `Subdivision.Endpoint.first`. -/
private theorem first_endpoint_inside_owc :
    0 ≤ Subdivision.Endpoint.first.parameter ∧ Subdivision.Endpoint.first.parameter ≤ 1 :=
  Subdivision.Endpoint.first.inside

/-- Zero-binder unit-interval proof for `Subdivision.Endpoint.last`. -/
private theorem last_endpoint_inside_owc :
    0 ≤ Subdivision.Endpoint.last.parameter ∧ Subdivision.Endpoint.last.parameter ≤ 1 :=
  Subdivision.Endpoint.last.inside

/-- Combine a pair of endpoint equalities with two sample equalities in a zero-binder context. -/
private theorem pair_eq_trans_symm {a b c d e f : Canonical}
    (h1 : a = b ∧ c = d) (h2 : e = b) (h3 : f = d) : a = e ∧ c = f :=
  ⟨h1.1.trans h2.symm, h1.2.trans h3.symm⟩

set_option cleanup.letToHave false in
/-- Closed statement for the single-edge existential dyadic depth bound on a plain `PreparedCap`. -/
@[expose] public def preparedCap_outerFanEdge_exists_depthStatement : Prop :=
  ∀ {sheets : Nat}
    {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {meshes : fineIdentified.Meshes} {coordinates : Coordinates fine} {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates sources current modelStart),
    Incidence meshes → Retains refined fine →
    sources.depth ≤ cells.depth + common →
    ∀ {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
      (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
      (bank : FaceQuery.CornerBank G cap)
      (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
      {branchSource : Cap neighborhoods (faces.holes[hole.val]'hole.isLt).index}
      (support : branchSource.FixedSlopeSupport higher),
      overlaps.cap.radius * 2 ≤ support.cap.radius →
      ∀ {ordTol : Rational}
        (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol),
        0 < ordTol →
        ∀ (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models paid.stage)
          (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models paid.stage)
          (capDepth sampleStage : Nat)
          (M_cap sourceBound radBound slopeBound stepScale target : Rational),
          0 ≤ M_cap →
          0 ≤ stepScale →
          ∀ (targetPos : 0 < target),
            preparedCap_outerFanEdge_endStage G cap bank index fan
              M_cap support.cap.box.diagonalSq target targetPos ≤ sampleStage →
            (let entry := AnnularQuery.fanEntry G cap index fan
             let row := Fin.cast G.collar.count_eq index
             (StripCoordinate.outerSecantScale G row * (entry.right - entry.left)) ^ 2 ≤ sourceBound) →
            M_cap * sourceBound ≤ stepScale →
            (∀ cell r s,
              let savedModel := (((models.get cell).get r).get s).2.val
              let boxO := savedModel.aligned.domain.2.val
              let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
              2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale ∧
              2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ stepScale) →
            (∀ cell r s,
              let b := (((models.get cell).get r).get s).2.val.region.bound
              max (1 + 4 / b) ((min 1 (b / 4)) / 4)⁻¹ ≤ radBound) →
            (let model := support.cap.neighborhoods
             let branch := (faces.holes[hole.val]'hole.isLt).index
             let margin : Rational := (model.separation higher).margin
             normSq (sheets : Canonical) * (model.box branch).normSqBound ^ (sheets - 1) * (margin / 8)⁻¹ ≤
               slopeBound) →
            (let ambient := domains.val.bank.ambient
             let baseBound := ((sheets - 1 : Nat) : Rational) *
               sumFin (fun r => denseLipschitzBound (firstRows.val r) ambient * radBound ^ (r.val + 1))
             let varBound := firstRows.reciprocalVariationBound ambient radBound
             let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
             ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
               (outerFanWedge_two_mul_lin_pos stepScale target targetPos) 0).ordTol) →
            (let ambient := domains.val.bank.ambient
             let baseBound := ((sheets - 1 : Nat) : Rational) *
               sumFin (fun r => denseLipschitzBound (lastRows.val r) ambient * radBound ^ (r.val + 1))
             let varBound := lastRows.reciprocalVariationBound ambient radBound
             let lin := (outerFanWedgeLinTarget stepScale target targetPos).val
             ordTol ≤ (requirementsOfScalars sourceBound radBound slopeBound baseBound varBound (2 * lin)
               (outerFanWedge_two_mul_lin_pos stepScale target targetPos) 0).ordTol) →
            (∀ st, capDepth ≤ st →
              firstRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
                (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound)) →
            (∀ st, capDepth ≤ st →
              lastRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
                (outerFanWedgeLinTarget stepScale target targetPos).val / (8 * max 1 sourceBound)) →
            (∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
              normSq ((support.prepareCornerPrimitive firstRows capDepth).1.value.eval b -
                (support.prepareCornerPrimitive firstRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a)) →
            (∀ {a b}, support.cap.box.Contains a → support.cap.box.Contains b →
              normSq ((support.prepareCornerPrimitive lastRows capDepth).1.value.eval b -
                (support.prepareCornerPrimitive lastRows capDepth).1.value.eval a) ≤ M_cap * normSq (b - a)) →
            (∀ (face : Fin cap.triangles.length) (corner : Fin 3),
              support.cap.box.Contains
                (FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap bank face corner) sampleStage)) →
            ∃ d0 : Nat, ∀ d, d0 ≤ d →
              PreparedCapOuterFanDefect G cap models firstRows lastRows bank index fan support
                firstPrim lastPrim capDepth sampleStage d target

set_option cleanup.letToHave false in
/-- Cross-chart dyadic wedge defect bound on a single plain `PreparedCap` outer-fan edge,
returning an existential dyadic depth floor purely in `Prop`. -/
public theorem preparedCap_outerFanEdge_exists_depth : preparedCap_outerFanEdge_exists_depthStatement :=
  fun {_ _ _ _ _ domains _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} G {_} cap
      {_ _ _ _ _ _ _ _} models assembly retains ordered {_ _} firstRows lastRows bank index fan
      {_} support radiusBound {_} paid ordTolPos firstPrim lastPrim capDepth
      sampleStage M_cap sourceBound radBound slopeBound stepScale target mNonneg stepScaleNonneg
      targetPos hEndStage hWidthSq hCapStep hOrdStep hRad hSlope hOrdL hOrdR hCapWidthL hCapWidthR
      lipL lipR hInside =>
    let face := cap.annularIndex index fan.castSucc
    let entry := AnnularQuery.fanEntry G cap index fan
    let outer := cap.subdivisionTail
    let row := Fin.cast G.collar.count_eq index
    let widthScale : Rational := StripCoordinate.outerSecantScale G row * (entry.right - entry.left)
    let startStream := (FaceQuery.CornerBank.outerFanStart G cap bank index fan
      first_endpoint_inside_owc zero_unit).2.2.input
    let finishStream := (FaceQuery.CornerBank.outerFanFinish G cap bank index fan
      last_endpoint_inside_owc zero_unit).2.2.input
    let hStartAt (st : Nat) :=
      FaceQuery.CornerBank.outerFanStart_sample G cap bank index fan
        first_endpoint_inside_owc zero_unit st
    let hFinishAt (st : Nat) :=
      FaceQuery.CornerBank.outerFanFinish_sample G cap bank index fan
        last_endpoint_inside_owc zero_unit st
    have hGaps := preparedCap_outerFanEdge_endStage_gaps G cap bank index fan
      first_endpoint_inside_owc last_endpoint_inside_owc
      M_cap support.cap.box.diagonalSq target targetPos hEndStage
    PreparedCapOuterFanDefect.of_exists_refinedEntry G cap models firstRows lastRows bank index fan
      support firstPrim lastPrim capDepth sampleStage target
      (refinedEntry_outerFan_exists_depth_from_cap (domains := domains) entry outer.spatial outer.words
        firstRows lastRows paid ordTolPos firstPrim lastPrim ordered assembly support
        capDepth sampleStage widthScale M_cap sourceBound radBound slopeBound stepScale target
        mNonneg stepScaleNonneg targetPos hWidthSq hCapStep hOrdStep hRad hSlope
        hOrdL hOrdR hCapWidthL hCapWidthR lipL lipR (hInside face 0) (hInside face 1)
        startStream finishStream (hStartAt sampleStage).symm (hFinishAt sampleStage).symm hGaps.1 hGaps.2
        (fun word samples baseTarget basePos =>
          prepareOuterFanCapData G cap bank index fan word retains samples baseTarget basePos)
        (outerFanCapEval G cap bank index fan)
        (fun word samples baseTarget basePos =>
          prepareOuterFanCapData_valid G cap bank index fan support radiusBound word retains samples
            baseTarget basePos)
        (fun word samples baseTarget basePos st =>
          pair_eq_trans_symm
            (prepareOuterFanCapData_endpoints G cap bank index fan word retains samples baseTarget basePos st)
            (hStartAt st) (hFinishAt st)))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
