module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeEndStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeDefect
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapData
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanCapDataValid
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeClocks
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Fixed-slope outer-fan (ordinary–cap) cross-chart dyadic wedge defect bound across all caps -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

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
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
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

end

section

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation FixedSlopeRow FixedSlopeSupportRadii)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.BoundaryCurve.Preparation (StripCoordinate)
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (AnnularQuery)

/-- Helper `(2 * x) / 2 = x` factored outside dependent telescopes. -/
private theorem two_mul_div_two_fan (x : Rational) : (2 * x) / 2 = x := by
  have h2 := Rat.Fraction.Field.div_mul_cancel_of_ne (2 * x) 2 (by decide : (2 : Rational) ≠ 0)
  exact Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Rational) ≠ 0) (h2.trans (by ring1))

/-- Constructive finite maximum of existential natural depth thresholds (zero `propext`). -/
public theorem exists_common_depth_fin :
    ∀ {n : Nat} {P : Fin n → Nat → Prop},
      (∀ i : Fin n, ∃ d0 : Nat, ∀ d, d0 ≤ d → P i d) →
      ∃ d0 : Nat, ∀ d, d0 ≤ d → ∀ i : Fin n, P i d
  | 0, _, _ => ⟨0, fun _ _ i => Fin.elim0 i⟩
  | k + 1, _, h => by
    rcases h ⟨0, Nat.succ_pos k⟩ with ⟨d0, hd0⟩
    rcases exists_common_depth_fin (fun j : Fin k => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with ⟨d1, hd1⟩
    refine ⟨max d0 d1, fun d hd i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact hd0 d ((Nat.Order.le_max_left d0 d1).trans hd)
    | ⟨j + 1, hj⟩ => exact hd1 d ((Nat.Order.le_max_right d0 d1).trans hd) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Three-level dependent finite maximum of existential natural depth thresholds. -/
public theorem exists_common_depth_fin3 {n1 : Nat} {n2 : Fin n1 → Nat} {n3 : (i : Fin n1) → Fin (n2 i) → Nat}
    {P : (i : Fin n1) → (j : Fin (n2 i)) → Fin (n3 i j) → Nat → Prop}
    (h : ∀ i j k, ∃ d0 : Nat, ∀ d, d0 ≤ d → P i j k d) :
    ∃ d0 : Nat, ∀ d, d0 ≤ d → ∀ i j k, P i j k d :=
  exists_common_depth_fin fun i =>
    exists_common_depth_fin fun j =>
      exists_common_depth_fin fun k => h i j k

set_option cleanup.letToHave false in
/-- Single outer-fan edge existential dyadic depth bound over `Caps`. -/
private theorem outerFanEdge_exists_depth
    {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized)
    {coordinates : Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates inverse current ordinaryStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    (attached : AttachmentPreparation fineRealized caps)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    (banks : caps.CornerBanks)
    (target : Rational) (targetPos : 0 < target)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models paid.stage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models paid.stage)
    (sampleStage capDepth : Nat)
    (entriesL : DependentVector (FixedSlopeRow frame banks firstRows sampleStage capDepth))
    (capFamily : Fin caps.counts.count)
    (index : Fin (saved.2.2.get
      (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)) :
    let sch := prepareOuterFanWedgeSchedule frame saved caps models firstRows lastRows banks target targetPos
    ordTol ≤ sch.ordTol →
    sch.capDepth ≤ capDepth →
    sch.endStage ≤ sampleStage →
    let hole := Fin.cast caps.counts.count_eq capFamily
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      @PreparedCapOuterFanDefect sheets curve neighborhoods higher original frame.domains prepared.faces
        prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
        realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
        (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
        fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
        (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
        caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
        (caps.counts.size_eq hole).symm (caps.get hole) coordinates savedPolynomial constants ceiling inverse
        current ordinaryStart models firstCoeffs lastCoeffs firstRows lastRows (banks.get hole) index fan
        (frame.get branch).1.val (frame.get branch).support paid.stage firstPrim lastPrim capDepth sampleStage d
        target := by
  intro sch hOrdTol hCapDepth hEndStage hole branch
  let support := (frame.get branch).support
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  have hSpec := prepareOuterFanWedgeSchedule_spec frame saved caps models firstRows lastRows banks target targetPos
  let stepScale := sch.stepScale
  have hStepNonneg := sch.stepScaleNonneg
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  have hAllowPos : 0 < 2 * lin.val := Arithmetic.mul_pos_direct (by decide) lin.property
  let row := Fin.cast G.collar.count_eq index
  let entry := AnnularQuery.fanEntry G cap index fan
  let capPrimL := (support.prepareCornerPrimitive firstRows capDepth).1
  let capPrimR := (support.prepareCornerPrimitive lastRows capDepth).1
  have hEndAt := (hSpec.2.2.2.2 capFamily index fan).trans hEndStage
  have hLG := capBranch_lip_and_gap frame firstRows lastRows branch (Nat.le_refl capDepth) capPrimL capPrimR
  have hWidthSq : (StripCoordinate.outerSecantScale G row * (entry.right - entry.left)) ^ 2 ≤
      maxOuterSecantSq saved :=
    (scaled_subinterval_sq_le (StripCoordinate.outerSecantScale_positive G row).le
      entry.bounds.1.1 entry.bounds.2.1.2 entry.bounds.2.2.1.le).trans
      (outerSecantSq_le_maxOuterSecantSq saved hole _)
  have hOrdL := (hOrdTol.trans hSpec.2.2.1.1).trans_eq
    (prepareOuterFanRequirements_ordTol_eq frame saved models firstRows (2 * lin.val) hAllowPos)
  have hOrdR := (hOrdTol.trans hSpec.2.2.1.2).trans_eq
    (prepareOuterFanRequirements_ordTol_eq frame saved models lastRows (2 * lin.val) hAllowPos)
  have hCapWidthL : ∀ st, capDepth ≤ st →
      firstRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        lin.val / (8 * max 1 (maxOuterSecantSq saved)) := fun st hSt => by
    have hW := outerFanRequirements_widthError_le frame saved models firstRows (2 * lin.val) hAllowPos
      branch (hSpec.2.2.2.1.1.trans hCapDepth) hSt
    rwa [two_mul_div_two_fan] at hW
  have hCapWidthR : ∀ st, capDepth ≤ st →
      lastRows.polynomialDensityError support.anchor support.cap.box (2 * capDepth) capDepth st ≤
        lin.val / (8 * max 1 (maxOuterSecantSq saved)) := fun st hSt => by
    have hW := outerFanRequirements_widthError_le frame saved models lastRows (2 * lin.val) hAllowPos
      branch (hSpec.2.2.2.1.2.trans hCapDepth) hSt
    rwa [two_mul_div_two_fan] at hW
  have hInside := fun face corner =>
    ((entriesL.get hole).1.val.property face corner) ▸ (entriesL.get hole).1.property face corner
  exact @preparedCap_outerFanEdge_exists_depth sheets curve neighborhoods higher original frame.domains prepared.faces
    prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
    realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
    (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
    fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
    (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
    caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) G (caps.counts.size_eq hole).symm cap
    fineRealized.meshes coordinates savedPolynomial constants ceiling inverse current ordinaryStart models
    attached.assembly fine.2.property.1 ordered firstCoeffs lastCoeffs firstRows lastRows (banks.get hole) index fan
    (frame.get branch).1.val support (radiusBound hole) ordTol paid ordTolPos firstPrim lastPrim
    capDepth sampleStage (capPairSlope frame firstRows lastRows branch) (maxOuterSecantSq saved)
    (maxLeafRadius models) (maxBranchSlopeBound frame) stepScale target
    (capPairSlope_nonneg frame firstRows lastRows branch) hStepNonneg targetPos
    hEndAt hWidthSq (hSpec.1 hole) hSpec.2.1
    (fun c r s => leafRadius_le_maxLeafRadius models c r s)
    (branchSlopeBound_le_maxBranchSlopeBound frame branch) hOrdL hOrdR hCapWidthL hCapWidthR
    hLG.1 hLG.2.1 hInside

set_option cleanup.letToHave false in
/-- There exists a common dyadic depth `d0` above which every outer-fan edge across all cap families
satisfies the cross-chart dyadic wedge defect bound `≤ target`, once `ordTol`, `capDepth`, and `sampleStage`
satisfy the stage-independent pre-stage schedule. -/
public theorem outerFanWedge_exists_depth
    {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (saved : realized.Collars start requested squareAt) {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps saved fine fineRealized)
    {coordinates : Coordinates fine.2.val}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {inverse : InverseSources prepared.cells savedPolynomial constants ceiling}
    {current ordinaryStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) coordinates inverse current ordinaryStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (radiusBound : FixedSlopeSupportRadii frame saved)
    (attached : AttachmentPreparation fineRealized caps)
    (ordered : inverse.depth ≤ prepared.cells.depth + fine.1)
    (banks : caps.CornerBanks)
    (target : Rational) (targetPos : 0 < target)
    {ordTol : Rational}
    (paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordTolPos : 0 < ordTol)
    (firstPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models paid.stage)
    (lastPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models paid.stage)
    (sampleStage capDepth : Nat)
    (entriesL : DependentVector (FixedSlopeRow frame banks firstRows sampleStage capDepth)) :
    let sch := prepareOuterFanWedgeSchedule frame saved caps models firstRows lastRows banks target targetPos
    ordTol ≤ sch.ordTol →
    sch.capDepth ≤ capDepth →
    sch.endStage ≤ sampleStage →
    ∃ d0 : Nat, ∀ d, d0 ≤ d →
      ∀ (capFamily : Fin caps.counts.count)
        (index : Fin (saved.2.2.get
          (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq capFamily
        let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
        @PreparedCapOuterFanDefect sheets curve neighborhoods higher original frame.domains prepared.faces
          prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
          realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
          (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
          fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
          (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
          caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
          (caps.counts.size_eq hole).symm (caps.get hole) coordinates savedPolynomial constants ceiling inverse
          current ordinaryStart models firstCoeffs lastCoeffs firstRows lastRows (banks.get hole) index fan
          (frame.get branch).1.val (frame.get branch).support paid.stage firstPrim lastPrim capDepth sampleStage d
          target :=
  fun hOrdTol hCapDepth hEndStage =>
    exists_common_depth_fin3 fun capFamily index fan =>
      outerFanEdge_exists_depth frame saved caps models firstRows lastRows radiusBound attached ordered banks
        target targetPos paid ordTolPos firstPrim lastPrim sampleStage capDepth entriesL capFamily index fan
        hOrdTol hCapDepth hEndStage

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
