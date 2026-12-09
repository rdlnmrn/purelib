module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.RimIncrement.Mismatch
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordMovement.Primitive
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitiveChart.Readback
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimSchedule
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Word.Readback
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.EndpointWord
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Clock-word movement and rim-endpoint mismatch bound from a paid coefficient floor -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseEvalNormBound twice_normSq_eval_zero_le_denseEvalNormBound denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signedStepQuartic)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (EndpointWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.ComponentPoint.NativeSteps.Chords (movementRate)
open BoundaryGrid.SourceComponentSampling (BranchPayments)
open BoundaryGrid.SourceVertexPayments
open BoundaryGrid.SourceVertexPayments.ClockWord

/-- Nonnegativity of `signedStepQuartic` when `chordFactor` is nonnegative. -/
private theorem signedStepQuartic_nonneg {qPoly xPoly : CoefficientPolynomial} {qBox xBox : Box}
    (reciprocal : DensePrimitive qPoly qBox) (ordinary : DensePrimitive xPoly xBox)
    (sourceScale targetScale chordFactor : Rational) (chordNonneg : 0 ≤ chordFactor) :
    0 ≤ signedStepQuartic reciprocal ordinary sourceScale targetScale chordFactor := by
  unfold signedStepQuartic
  have evalNonneg : 0 ≤ denseEvalNormBound xPoly xBox :=
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
      (Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _)).trans
      (twice_normSq_eval_zero_le_denseEvalNormBound xPoly xBox)
  have term1 : 0 ≤ 8 * (reciprocal.remainderBound + 2 * denseEvalNormBound xPoly xBox * chordFactor) *
      sourceScale ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide)
        ((Arithmetic.add_le_add_direct reciprocal.remainderBound_nonnegative
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct (by decide) evalNonneg)
            chordNonneg)).trans_eq' (by ring1)))
      (Arithmetic.sq_nonneg_direct sourceScale)
  have term2 : 0 ≤ 8 * ordinary.remainderBound * targetScale ^ 2 :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) ordinary.remainderBound_nonnegative)
      (Arithmetic.sq_nonneg_direct targetScale)
  exact (Arithmetic.add_le_add_direct term1 term2).trans_eq' (by ring1)

/-- The squared difference of two points in `[0, 1]` is at most `1`. -/
private theorem unit_diff_sq_le_one {a b : Rational} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (b - a) ^ 2 ≤ 1 := by
  have upper : b - a ≤ 1 := (Arithmetic.sub_le_sub_direct hb.2 ha.1).trans_eq (by ring1)
  have lower : -(1 : Rational) ≤ b - a := (by ring1 : -(1 : Rational) = 0 - 1).trans_le
    (Arithmetic.sub_le_sub_direct hb.1 ha.2)
  rcases Basic.le_total (0 : Rational) (b - a) with nonneg | neg
  · have sqEq : (b - a) ^ 2 = (b - a) * (b - a) := by ring1
    rw [sqEq]
    exact (Arithmetic.mul_le_mul_direct upper upper nonneg (by decide)).trans_eq (by ring1)
  · have flipNonneg : 0 ≤ -(b - a) := (by ring1 : (0 : Rational) = -0).trans_le (Arithmetic.neg_le_neg_direct neg)
    have flipUpper : -(b - a) ≤ 1 := (Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)
    have sqEq : (b - a) ^ 2 = (-(b - a)) * (-(b - a)) := by ring1
    rw [sqEq]
    exact (Arithmetic.mul_le_mul_direct flipUpper flipUpper flipNonneg (by decide)).trans_eq (by ring1)

/-- Closed statement: combine a paid coefficient floor with word movement and rim endpoint bounds. -/
@[expose] public def RimEdgeFromCoeffStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
    (sheet : Fin sheets) {initial requested : Nat}
    {branch : BranchPayments (prepareReciprocals charts refRows 3) saved.radius}
    {bank : Fibres.ParameterBank saved requested}
    (vertexPayments : SourceVertexPayments.{0} saved branch source coordinates sheet initial requested bank)
    {relativeDepth : Nat} (intervals : List Subdivision.ParameterEdge)
    (_intervalsRead : intervals = Subdivision.dyadicEdges relativeDepth .first .last)
    (hostOrd : Fin intervals.length)
    {xPoly : CoefficientPolynomial} {xBox : Box} (hostPrim : DensePrimitive xPoly xBox)
    {original count : Nat} {diskComp : Fin count} {rimWord : List (OrientedEdge original)}
    (disk : Disk diskComp rimWord)
    (chart : Fin prepared.components.components.length)
    (_chartEq : vertexPayments.values.endpoints.val.1.component = chart)
    (rim : Fin rimWord.length → ChartParameter (prepareReciprocals charts rows 3) chart)
    (diskObsStage diskModelStage : Nat)
    (installed : (prepareReciprocals charts rows 3).DiskRimPreparation chart disk rim diskObsStage diskModelStage)
    (position : Fin rimWord.length)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (varBound : Rational) (diskFloor : Nat) (ordStart ordFinish : Canonical),
    let req := rimRequirementsOfScalars (maxRimSourceScale saved) varBound (ComponentPoint.boundaryTangentBound saved)
      allowance allowancePos diskFloor
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let lip := denseLipschitzBound installed.2.2.1.1.val.primitive.value
      ((prepareReciprocals charts rows 3).seed chart).domain
    let interval := intervals.get hostOrd
    quarterRadius (rim position).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    quarterRadius (rim next).val.errorScale diskObsStage ≤ (rimEndpointTarget lip allowance allowancePos).val →
    (∀ (depth : Nat) (endpoints : EndpointWord depth interval.left interval.right)
      (word : ClockWord vertexPayments endpoints.val),
      (∀ v : Fin endpoints.val.length, xBox.Contains (ordinaryAt vertexPayments word v)) ∧
      (hostPrim.value.eval (ordinaryAt vertexPayments word endpoints.last) -
        hostPrim.value.eval (ordinaryAt vertexPayments word endpoints.first) =
        hostPrim.value.eval ordFinish - hostPrim.value.eval ordStart) ∧
      (∃ coeffFloor : Nat, ∀ (stage : Nat), coeffFloor ≤ stage →
        ∀ (idx : Fin (Subdivision.dyadicEdges depth interval.left interval.right).length),
          let lastIdx := endpoints.rightIndex idx
          let q := reciprocalAt vertexPayments word stage lastIdx
          let x := ordinaryAt vertexPayments word lastIdx
          let tan := -(curve.infinityBasePower : Canonical) * (q ^ (curve.infinityBasePower + 1))⁻¹
          normSq (installed.2.2.1.1.val.polynomial.eval q - xPoly.eval x * tan) ≤ req.coefficientBound)) →
    (∀ (depth : Nat) (endpoints : EndpointWord depth interval.left interval.right),
      let firstPt := ScheduledPoint.point vertexPayments
        (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
          vertexPayments (endpoints.get endpoints.first))
      let finishPt := ScheduledPoint.point vertexPayments
        (atScheduledClock curve prepared charts refRows (prepareReciprocals charts refRows 3)
          vertexPayments (endpoints.get endpoints.last))
      Equivalent firstPt.boundaryParameter.toApproximation (rim position).val.toApproximation ×
        Equivalent finishPt.boundaryParameter.toApproximation (rim next).val.toApproximation) →
    let corners := installed.2.2.2.val (Fin.cast disk.word_length.symm position)
    normSq ((corners 2 - corners 1) + (hostPrim.value.eval ordFinish - hostPrim.value.eval ordStart)) ≤ allowance

set_option cleanup.letToHave false in
/-- Combine paid coefficient floors, clock-word movement, and installed rim endpoint bounds. -/
public theorem rimEdgeFromCoeff : RimEdgeFromCoeffStatement := by
  intro sheets curve prepared charts refCoeffs refRows neighborhoods higher movementStart saved
    coefficients rows source coordinates sheet initial requested branch bank vertexPayments
    relativeDepth intervals intervalsRead hostOrd xPoly xBox hostPrim original count diskComp
    rimWord disk chart chartEq rim diskObsStage diskModelStage installed position allowance
    allowancePos varBound diskFloor ordStart ordFinish req next lip interval firstObsPaid
    finishObsPaid wordFacts endpointsEquiv corners
  let retained := prepareReciprocals charts rows 3
  let refRetained := prepareReciprocals charts refRows 3
  let diskMixed := installed.2.2.1.1.val
  let sourceScale := 8 * (movementRate saved source) ^ 2
  let minAdditional := ComponentSampling.PaidVertices.depth saved.radius branch vertexPayments.values - relativeDepth
  let quarticScale := signedStepQuartic diskMixed.primitive hostPrim sourceScale
    (ordinarySpanSq saved source) (inverseChordFactor vertexPayments) *
    ((interval.right.parameter - interval.left.parameter) ^ 2) ^ 2
  have quarticNonneg : 0 ≤ quarticScale :=
    Arithmetic.mul_nonneg_direct
      (signedStepQuartic_nonneg diskMixed.primitive hostPrim sourceScale
        (ordinarySpanSq saved source) (inverseChordFactor vertexPayments)
        (inverseChordFactor_nonnegative vertexPayments))
      (Arithmetic.sq_nonneg_direct _)
  have halfWordPos : 0 < req.wordTarget / 2 := Field.div_pos_direct req.wordTargetPos (by decide)
  suffices hPay : ∀ (payment : Selection quarticScale minAdditional (req.wordTarget / 2)),
      normSq ((corners 2 - corners 1) + (hostPrim.value.eval ordFinish - hostPrim.value.eval ordStart)) ≤ allowance from
    hPay (Selection.build quarticScale quarticNonneg minAdditional (req.wordTarget / 2) halfWordPos)
  intro payment
  let endpoints := EndpointWord.build payment.stage interval.left interval.right
  let word := prepareClockWord vertexPayments endpoints.val
  let entries := prepareQEntries vertexPayments word
  suffices hObs : ∀ (obsErr : {error : Rational // 0 < error ∧ 0 < error / 8 ∧
      Purelib.Integration.Polynomial.Gaussian.Cell.Primitive.signedStepResidual diskMixed.primitive hostPrim 0
        req.coefficientBound (inverseChordFactor vertexPayments) (8 * error ^ 2) (8 * (error / 8)) ≤
        EndpointWord.incrementObservationAllowance payment.stage req.wordTarget}),
      normSq ((corners 2 - corners 1) + (hostPrim.value.eval ordFinish - hostPrim.value.eval ordStart)) ≤ allowance from
    hObs (EndpointWord.prepareSignedObservationError diskMixed.primitive hostPrim
      req.coefficientBound (inverseChordFactor vertexPayments) payment.stage req.wordTarget req.wordTargetPos)
  intro obsErr
  have traceFits : ComponentSampling.PaidVertices.depth saved.radius branch vertexPayments.values ≤
      relativeDepth + payment.stage := by
    have hGe : minAdditional ≤ payment.stage := payment.lower
    omega
  suffices hMove : ∀ (movement : Movement vertexPayments intervals hostOrd endpoints word obsErr.val)
      (basePaid : Selection (baseObservationScale vertexPayments word) 0 (obsErr.val / 8)),
      normSq ((corners 2 - corners 1) + (hostPrim.value.eval ordFinish - hostPrim.value.eval ordStart)) ≤ allowance from
    hMove (prepareMovement vertexPayments intervals hostOrd endpoints word intervalsRead entries
      traceFits obsErr.val obsErr.property.1)
      (prepareBaseObservation vertexPayments word 0 (obsErr.val / 8) obsErr.property.2.1)
  intro movement basePaid
  rcases wordFacts payment.stage endpoints word with ⟨insideX, hostIncEq, ⟨coeffFloor, coeffPaidAt⟩⟩
  let endTarget := rimEndpointTarget lip allowance allowancePos
  let epEquivs := endpointsEquiv payment.stage endpoints
  have domEq : (refRetained.seed vertexPayments.values.endpoints.val.1.component).domain =
      (retained.seed chart).domain :=
    (congrArg (fun c => (refRetained.seed c).domain) chartEq).trans
      (prepareReciprocals_model_geometry_eq refRows rows charts 3 0 chart).1
  let firstParam : ChartParameter retained chart :=
    ⟨(chartParameterAt vertexPayments word endpoints.first).val,
      fun s => domEq ▸ (chartParameterAt vertexPayments word endpoints.first).property s⟩
  let finishParam : ChartParameter retained chart :=
    ⟨(chartParameterAt vertexPayments word endpoints.last).val,
      fun s => domEq ▸ (chartParameterAt vertexPayments word endpoints.last).property s⟩
  have firstProgEq : firstParam.val =
      (ScheduledPoint.point vertexPayments (atScheduledClock curve prepared charts refRows refRetained
        vertexPayments (endpoints.get endpoints.first))).boundaryParameter :=
    (chartParameterAt_program vertexPayments word endpoints.first).trans
      (prepareClockWord_boundaryParameterAt vertexPayments endpoints.first)
  have finishProgEq : finishParam.val =
      (ScheduledPoint.point vertexPayments (atScheduledClock curve prepared charts refRows refRetained
        vertexPayments (endpoints.get endpoints.last))).boundaryParameter :=
    (chartParameterAt_program vertexPayments word endpoints.last).trans
      (prepareClockWord_boundaryParameterAt vertexPayments endpoints.last)
  let firstEquiv : Equivalent firstParam.val.toApproximation (rim position).val.toApproximation :=
    epEquivs.1.withSamples firstParam.val.toApproximation (rim position).val.toApproximation
      (fun s => congrArg (fun p : GeometricApproximation => p.sample s) firstProgEq) (fun _ => rfl)
  let finishEquiv : Equivalent finishParam.val.toApproximation (rim next).val.toApproximation :=
    epEquivs.2.withSamples finishParam.val.toApproximation (rim next).val.toApproximation
      (fun s => congrArg (fun p : GeometricApproximation => p.sample s) finishProgEq) (fun _ => rfl)
  let firstComp := firstEquiv.compare 0 diskObsStage endTarget.val endTarget.property
  let finishComp := finishEquiv.compare 0 diskObsStage endTarget.val endTarget.property
  let stage1 := Nat.max basePaid.stage movement.2.val
  let stage2 := Nat.max firstComp.leftIndex finishComp.leftIndex
  let sampleStage := Nat.max stage1 (Nat.max coeffFloor stage2)
  have stage1Le : stage1 ≤ sampleStage := Purelib.Data.Nat.Order.le_max_left _ _
  have coeffLe : coeffFloor ≤ sampleStage :=
    (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have stage2Le : stage2 ≤ sampleStage :=
    (Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  have firstLe : firstComp.leftIndex ≤ sampleStage := (Purelib.Data.Nat.Order.le_max_left _ _).trans stage2Le
  have finishLe : finishComp.leftIndex ≤ sampleStage := (Purelib.Data.Nat.Order.le_max_right _ _).trans stage2Le
  have insideQ (v : Fin endpoints.val.length) :
      (retained.seed chart).domain.Contains (reciprocalAt vertexPayments word sampleStage v) :=
    domEq ▸ parameterSample_inside vertexPayments word v sampleStage
  have wordLt := signedPrimitiveIncrement_lt_of_movement vertexPayments diskMixed.primitive hostPrim
    intervals hostOrd obsErr.val req.coefficientBound (obsErr.val / 8) req.wordTarget minAdditional
    payment endpoints word movement basePaid sampleStage stage1Le insideQ insideX
    (coeffPaidAt sampleStage coeffLe) obsErr.property.2.2
  have wordBound :
      (4 * req.coefficientBound * sourceScale) * (interval.right.parameter - interval.left.parameter) ^ 2 +
        req.wordTarget ≤ allowance / 4 :=
    rim_word_budget_le allowancePos diskFloor (rimSourceScale_le_maxRimSourceScale saved source)
      (Arithmetic.sq_nonneg_direct _) (unit_diff_sq_le_one interval.left.inside interval.right.inside)
  have signedLt := wordLt.trans_le wordBound
  have signedEq := signed_increment_eq vertexPayments word endpoints.first endpoints.last
    hostPrim.value diskMixed.primitive.value sampleStage
  have observedLt := (congrArg normSq signedEq).symm.trans_lt signedLt
  have rimLt := installed.rim_plus_increment_lt position firstParam finishParam firstComp sampleStage firstLe
    (hostPrim.value.eval (ordinaryAt vertexPayments word endpoints.last) -
      hostPrim.value.eval (ordinaryAt vertexPayments word endpoints.first))
    (allowance / 4) finishComp finishLe observedLt
  have rimHostLt := (congrArg (fun d : Canonical => normSq ((corners 2 - corners 1) + d)) hostIncEq).symm.trans_lt rimLt
  have lipNonneg : 0 ≤ lip := (denseLipschitzBound_pos _ _).le
  exact (rimHostLt.trans_le (rim_endpoint_total_le allowancePos lipNonneg firstObsPaid finishObsPaid)).le

end Purelib.Curves.Superelliptic.Periods.HigherDegree
