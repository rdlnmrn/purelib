module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyScaling
import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
public import Purelib.Geometry.Rational.Affine.Segment.Directions
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.SynchronizedQuotient
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
import Purelib.Topology.Surface.DiskClosure.Periods.Jump
public import Purelib.Topology.Surface.DiskClosure.Periods.Sources
import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary.PeriodMatrix.Inverse
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Sewing.SewnEnergyCombination
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Topology.Surface.Boundary.WeightedRowBudgets
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Approximation.Matrix.Operational.SampleBounds
import Purelib.Integration.Periods.NamedMatrixActionBound
import Purelib.Topology.Surface.Boundary.BoundaryContactErrors
import Purelib.Topology.Surface.Boundary.DualCoordinateBounds
import Purelib.Topology.Surface.Boundary.HandleAreaBudgets
import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.AreaBounds
import Purelib.Topology.Surface.Cut.GeneratorBounds
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.BoundaryContact
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.Span
import Purelib.Topology.Surface.Word.NormalFormMagnitude

/-! # Pure topological energy tail, A-period inverse, and normalized period matrix -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Topology.Surface.Boundary.WeightedRowBudgets (CoefficientRows)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (NamedMatrix ScaledInverseCertificate TailSynchronizedPreparation normalize prepareTailSynchronizedQuotient)
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
  (ChartPeriodAmplifications chartBasisCornerValues prepareChartPeriodAmplifications
    prepareChartSourceNamedPeriods)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactErrors (BoundaryContactRequest)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Boundary.DualCoordinateBounds (DualMagnitude)
open Purelib.Topology.Surface.Boundary.HandleAreaBudgets (HandleAreaBudget)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.SewnEnergyBoundary (prepareNamedRawEnergyTail)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveAccounting (shape)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Word
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
  (closedEnergyReserve closedEnergyReserve_positive)

/-- Retained action bounds, scalar floor, scaled inverse, normalized matrix `Ω = A⁻¹ B`, and synchronized quotient. -/
public structure PeriodNormalization {g : Nat} (aMatrix bMatrix : NamedMatrix g) where
  /-- The retained uniform action bound on A. -/
  aBound : UniformActionBound aMatrix
  /-- The retained uniform action bound on B. -/
  bBound : UniformActionBound bMatrix
  /-- The retained scalar tail lower certificate on det(A). -/
  scalarFloor : ScalarTailLowerCertificate aMatrix
  /-- The retained scaled inverse certificate on A. -/
  aInverse : ScaledInverseCertificate aMatrix
  /-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
  omega : NamedMatrix g
  /-- Defining equation of the normalized period matrix. -/
  omega_eq : omega = normalize aMatrix bMatrix aInverse
  /-- The synchronized tail quotient giving strict positivity of `Im(Ω)`. -/
  synchronized : TailSynchronizedPreparation aMatrix bMatrix scalarFloor

/-- Flat nominal package of named period matrices, raw energy tail, A-inverse, normalized matrix, and positivity. -/
public structure HigherDegreeEnergyPackage
    {vertexCount faceCount g : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {patch : SewnPatch faces}
    (cycles : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3) where
  /-- The retained period-coefficient weights for `cycles.namedMatrices`. -/
  weights : DependentVector cycles.PeriodCoefficients
  /-- The retained chord refinement programs for each basis differential. -/
  models : Vec (Vec RefinementProgram cycles.1.word.alphabet.count) g
  /-- The retained named A-period matrix. -/
  aMatrix : NamedMatrix g
  /-- The retained named B-period matrix. -/
  bMatrix : NamedMatrix g
  /-- Defining identity linking `(aMatrix, bMatrix)` to `cycles.namedMatrices`. -/
  names_eq : (aMatrix, bMatrix) = cycles.namedMatrices count weights models
  /-- The retained uniform contact rates for all basis differentials and chords. -/
  rates : Fin g → Fin cycles.1.word.alphabet.count → Rational
  /-- The retained sample bounds on the named A/B matrices. -/
  bounds : NamedMatrix.SampleBounds (cycles.namedMatrices count weights models).1
    (cycles.namedMatrices count weights models).2
  /-- The retained raw unnormalized A/B energy tail. -/
  rawEnergy : RawEnergyTail aMatrix bMatrix
  /-- Retained action bounds, inverse certificate, normalized matrix `Ω`, and synchronized quotient. -/
  norm : PeriodNormalization aMatrix bMatrix
  /-- Every basis chord jump obeys `quarterRadius (rates j chord) stage` at every stage. -/
  chordPaid : ∀ stage (j : Fin g) (chord : Fin cycles.1.word.alphabet.count),
    let path := cycles.2.2.1.val.cycles chord
    let sewn := ((EnergySurfaces.build patch (basisAt stage)).get j).sewn
    normSq ((sewn.values path.finish - sewn.values path.start) -
      (((models j) chord).model stage).integralSample) ≤ quarterRadius (rates j chord) stage

namespace HigherDegreeEnergyPackage

variable {vertexCount faceCount g : Nat}
  {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces}
  {cycles : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor}
  {count : cycles.2.1.2.pivots.length = g}
  {basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3}

/-- The retained uniform action bound on A. -/
@[expose] public def aBound (E : HigherDegreeEnergyPackage cycles count basisAt) : UniformActionBound E.aMatrix :=
  E.norm.aBound
/-- The retained uniform action bound on B. -/
@[expose] public def bBound (E : HigherDegreeEnergyPackage cycles count basisAt) : UniformActionBound E.bMatrix :=
  E.norm.bBound
/-- The retained scalar tail lower certificate on det(A). -/
@[expose] public def scalarFloor (E : HigherDegreeEnergyPackage cycles count basisAt) :
    ScalarTailLowerCertificate E.aMatrix := E.norm.scalarFloor
/-- The retained scaled inverse certificate on A. -/
@[expose] public def aInverse (E : HigherDegreeEnergyPackage cycles count basisAt) :
    ScaledInverseCertificate E.aMatrix := E.norm.aInverse
/-- The retained normalized period matrix `Ω = A⁻¹ B`. -/
@[expose] public def omega (E : HigherDegreeEnergyPackage cycles count basisAt) : NamedMatrix g :=
  E.norm.omega
/-- Defining equation of the normalized period matrix. -/
public theorem omega_eq (E : HigherDegreeEnergyPackage cycles count basisAt) :
    E.omega = normalize E.aMatrix E.bMatrix E.aInverse := E.norm.omega_eq
/-- The synchronized tail quotient giving strict positivity of `Im(Ω)`. -/
@[expose] public def synchronized (E : HigherDegreeEnergyPackage cycles count basisAt) :
    TailSynchronizedPreparation E.aMatrix E.bMatrix E.scalarFloor := E.norm.synchronized

end HigherDegreeEnergyPackage

/-- Two `NormalFormArea` witnesses over equal generator vectors have equal areas. -/
private theorem normalFormArea_area_eq {count : Nat}
    {matrix : LinearAlgebra.Matrix.IntegralMatrix count}
    {raw : List (LinearAlgebra.Alternating.Handle.Basic.PivotIndices count)}
    {normal : LinearAlgebra.Alternating.NormalForm matrix raw}
    {v1 v2 : Vec PrimitivePoint count}
    (a1 : NormalFormArea normal v1) (a2 : NormalFormArea normal v2) (hEq : v1 = v2) :
    a1.area = a2.area := by
  cases hEq
  rw [a1.area_eq, a2.area_eq, a1.left_eq, a2.left_eq, a1.right_eq, a2.right_eq]

/-- Helper proving the uniform quadratic energy floor for arbitrary Gaussian vectors from normalized handle bounds. -/
private theorem floorBound_of_normalized
    {vertexCount faceCount g : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {patch : SewnPatch faces}
    (cycles : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (basisAt : Nat → Fin g → Fin faceCount → PrimitiveValues 3)
    (bank : ContactBank patch.assembly)
    (contacts : BoundaryContactBank patch.cut cycles.1.pairing)
    (basisMismatch : ∀ stage (j : Fin g), bank.totalMismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (basisExposed : ∀ stage (j : Fin g) (index : Fin cycles.1.pairing.pairs.length),
      (contacts.entries.get index).contact.mismatch (basisAt stage j) ≤ quarterRadius 1 stage)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    (uniformSpan : Rational)
    (combValues : Nat → GaussianVector g → Fin faceCount → PrimitiveValues 3)
    (combLinear : ∀ stage (c : GaussianVector g) face first last,
      combValues stage c face last - combValues stage c face first =
        sumFin fun j : Fin g => c j *
          (basisAt stage j face last - basisAt stage j face first))
    (combSpanPaid : ∀ stage (c : GaussianVector g), (∀ j, normSq (c j) ≤ 2) →
      ∀ face first last, coordinateLength (combValues stage c face last - combValues stage c face first) ≤ uniformSpan)
    (normalizedHandleEnergy : ∀ stage (c : GaussianVector g),
      NonzeroGaussianVector c → (∀ j, normSq (c j) ≤ 2) → 1 ≤ Norm.vector c →
      let sample := CachedSample.build patch (combValues stage c)
      let reserve := closedEnergyReserve ordFloor
      let reservePos := closedEnergyReserve_positive ordFloorPos
      let req := patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
      ∀ (area : WordArea.CutBoundaryWord.AreaSample cycles.1.word sample.energyValues
          (sample.energyValues patch.cut.anchor))
        (evaluated : NormalFormArea cycles.2.1.2.normal area.values),
        bank.totalMismatch (combValues stage c) ≤ min req.1.sewing.tolerance req.2.tolerance →
        (∀ idx, (contacts.entries.get idx).contact.mismatch (combValues stage c) ≤ req.2.tolerance) →
        ordFloor / 2 < (2 * evaluated.area).im / 4)
    (dual : DualMagnitude cycles.2.1.2.normal.reduction)
    (areaBudget : HandleAreaBudget
      (dual.factor * (4 * ((patch.faceIndices.length : Rational) * uniformSpan) ^ 2))
      cycles.2.1.2.pivots.length ((ordFloor / 2) ^ 2))
    (coeffProfile : CoefficientRows cycles.2.2.2.val)
    (pairReq : BoundaryContactRequest patch.assembly
      (cycles.2.2.wordErrorTarget coeffProfile areaBudget.rowTarget))
    {floorStage : Nat}
    (floorAcc :
      let reserve := closedEnergyReserve ordFloor
      let reservePos := closedEnergyReserve_positive ordFloorPos
      let relReq := patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
      let commonTol := min (min relReq.1.sewing.tolerance relReq.2.tolerance) pairReq.tolerance
      quarterRadius (2 * (g : Rational) * (g : Rational) + 1) floorStage <
        min commonTol (bank.perContactAllowance commonTol))
    (stage : Nat) (hStage : floorStage ≤ stage) (c : GaussianVector g) :
    let surfaces := EnergySurfaces.build patch (basisAt stage)
    let reading := cycles.2.2.samplePrimitive cycles.2.1
      (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word (combinedValues surfaces c)
        (combinedValues surfaces c patch.cut.anchor))
    let rows := cycles.2.2.sampleIncrementRows reading
    (ordFloor / 8) * coefficientNormSq c ≤ (rows.area cycles.2.1).im / 2 := by
  intro surfaces reading rows
  match decideZeroOrNonzero c with
  | PSum.inl hZero =>
    have hNormZero : coefficientNormSq c = 0 := by
      have hEq : coefficientNormSq c = sumFin (fun j : Fin g => normSq (c j)) :=
        (sumFin_congr fun j => normSq_eq_canonical (c j)).symm
      rw [hEq]
      exact (sumFin_congr fun j => (congrArg normSq (hZero j)).trans Data.Gaussian.Norm.Basic.normSq_zero).trans
        Algebra.FiniteSum.Fin.sumFin_zero
    have hMapZero : Data.Vector.map (scale 0) c = c :=
      Data.Vector.Basic.vector_ext fun j => by
        rw [Data.Vector.Basic.map_apply, scale_zero_left, hZero j]
    have hSc := incrementRows_area_scale cycles surfaces 0 c reading rows
      (cycles.2.2.samplePrimitive cycles.2.1
        (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word (combinedValues surfaces (Data.Vector.map (scale 0) c))
          (combinedValues surfaces (Data.Vector.map (scale 0) c) patch.cut.anchor)))
      (cycles.2.2.sampleIncrementRows _)
    rw [hMapZero] at hSc
    rw [hNormZero]
    exact zero_floor_trivial (ordFloor / 8) (rows.area cycles.2.1).im hSc
  | PSum.inr nz =>
    have hM : 0 < Norm.vector c :=
      (Data.Gaussian.Norm.Basic.normSq_pos nz.coefficient_nonzero).trans_le
        (Norm.coordinate_le_vector c nz.index)
    let scaled := rationalScaleIntoUnitTwo hM
    let s := scaled.val
    have hsPos : 0 < s := scaled.property.1
    have hLo : 1 ≤ s ^ 2 * Norm.vector c := scaled.property.2.1
    have hHi : s ^ 2 * Norm.vector c ≤ 2 := scaled.property.2.2
    let u := Data.Vector.map (scale s) c
    have hNormU : Norm.vector u = s ^ 2 * Norm.vector c := Norm.vector_scale s c
    have hULo : 1 ≤ Norm.vector u := hNormU ▸ hLo
    have hUUnit (j : Fin g) : normSq (u j) ≤ 2 :=
      (Norm.coordinate_le_vector u j).trans (hNormU.trans_le hHi)
    have hUNz : NonzeroGaussianVector u :=
      ⟨nz.index, fun hEq => by
        have hNormEq := congrArg normSq hEq
        rw [Data.Vector.Basic.map_apply, Data.Gaussian.Scale.normSq_scale,
          Data.Gaussian.Norm.Basic.normSq_zero] at hNormEq
        exact (Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct hsPos 2)
          (Data.Gaussian.Norm.Basic.normSq_pos nz.coefficient_nonzero)).ne' hNormEq⟩
    let reserve := closedEnergyReserve ordFloor
    let reservePos := closedEnergyReserve_positive ordFloorPos
    let relReq := patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
    let commonTol := min (min relReq.1.sewing.tolerance relReq.2.tolerance) pairReq.tolerance
    have hCommonTolPos : 0 < commonTol :=
      Basic.lt_min (Basic.lt_min relReq.1.sewing.tolerance_positive relReq.2.tolerance_positive)
        pairReq.tolerance_positive
    let targetAllowance := min commonTol (bank.perContactAllowance commonTol)
    have hSumQuarter :
        2 * (g : Rational) * sumFin (fun _ : Fin g => quarterRadius 1 stage) ≤ targetAllowance := by
      rw [sumFin_const_rat]
      exact (weighted_quarter_le g floorStage stage hStage).trans floorAcc.le
    have hScaleNonneg : 0 ≤ 2 * (g : Rational) :=
      Arithmetic.mul_nonneg_direct (by decide) (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le g))
    have hBankLe : bank.totalMismatch (combValues stage u) ≤ commonTol := by
      have hSumBasis :
          sumFin (fun j : Fin g => bank.totalMismatch (basisAt stage j)) ≤
            sumFin (fun _ : Fin g => quarterRadius 1 stage) :=
        Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ (basisMismatch stage)
      have hWeighted :
          2 * (g : Rational) * sumFin (fun j : Fin g => bank.totalMismatch (basisAt stage j)) ≤
            bank.perContactAllowance commonTol :=
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hSumBasis hScaleNonneg).trans
          (hSumQuarter.trans (Basic.min_le_right _ _))
      exact (totalMismatch_linear_lt bank hUUnit (combValues stage u) (basisAt stage)
        (combLinear stage u) hCommonTolPos hWeighted).le
    have hExposedLe (idx : Fin cycles.1.pairing.pairs.length) :
        (contacts.entries.get idx).contact.mismatch (combValues stage u) ≤ commonTol := by
      have hLin := contactMismatch_linear_le hUUnit (combValues stage u) (basisAt stage)
        (combLinear stage u) (contacts.entries.get idx).contact
      have hSumExp :
          sumFin (fun j : Fin g => (contacts.entries.get idx).contact.mismatch (basisAt stage j)) ≤
            sumFin (fun _ : Fin g => quarterRadius 1 stage) :=
        Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ (fun j => basisExposed stage j idx)
      exact hLin.trans
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct hSumExp hScaleNonneg).trans
          (hSumQuarter.trans (Basic.min_le_left _ _)))
    let sampleU := CachedSample.build patch (combValues stage u)
    let areaU := WordArea.CutBoundaryWord.AreaSample.build cycles.1.word sampleU.energyValues
      (sampleU.energyValues patch.cut.anchor)
    let evalU := NormalFormArea.build cycles.2.1.2.normal areaU.values
    have hEvalGt : ordFloor / 2 < (2 * evalU.area).im / 4 :=
      normalizedHandleEnergy stage u hUNz hUUnit hULo areaU evalU
        (hBankLe.trans (Basic.min_le_left _ _))
        (fun idx => (hExposedLe idx).trans ((Basic.min_le_left _ _).trans (Basic.min_le_right _ _)))
    let readU := cycles.2.2.samplePrimitive cycles.2.1
      (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word (combinedValues surfaces u)
        (combinedValues surfaces u patch.cut.anchor))
    let rowsU := cycles.2.2.sampleIncrementRows readU
    have hShift (v : Fin patch.cut.count) :
        (sampleU.energyValues v).sub (sampleU.energyValues patch.cut.anchor) =
          combinedValues surfaces u v :=
      cachedSample_energyValues_sub_anchor_eq_combined patch u (combValues stage u)
        (basisAt stage) (combLinear stage u) v
    have hGenEq : readU.wordArea.values = areaU.values :=
      readU.wordArea.values_eq.trans
        ((generatorValues_eq_of_sub_anchor cycles.1.word sampleU.energyValues
          (combinedValues surfaces u) patch.cut.anchor hShift).trans areaU.values_eq.symm)
    have hAreaEq : readU.normalArea.area = evalU.area :=
      normalFormArea_area_eq readU.normalArea evalU hGenEq
    let vertexBound := ((patch.faceIndices.length : Rational) * uniformSpan) ^ 2
    have hVertBound (v : Fin patch.cut.count) :
        PrimitivePoint.Bounded (combinedValues surfaces u v) vertexBound := by
      have hNorm := CachedSample.build_relative_normSq_le (patch := patch)
        (localValues := combValues stage u) (combSpanPaid stage u hUUnit) v
      have hRightEq : (combinedValues surfaces u v).right =
          sampleU.sewn.values v - sampleU.sewn.values patch.cut.anchor := by
        rw [← hShift v, PrimitivePoint.sub, sampleU.energyValues_eq v,
          sampleU.energyValues_eq patch.cut.anchor]
        rfl
      have hLeftEq : (combinedValues surfaces u v).left =
          conj (sampleU.sewn.values v - sampleU.sewn.values patch.cut.anchor) := by
        rw [← hShift v, PrimitivePoint.sub, sampleU.energyValues_eq v,
          sampleU.energyValues_eq patch.cut.anchor]
        exact conj_sub_eq_local _ _
      refine ⟨?_, ?_⟩
      · rw [hLeftEq, ← normSq_eq_canonical, Data.Gaussian.Norm.Basic.normSq_conj]; exact hNorm
      · rw [hRightEq, ← normSq_eq_canonical]; exact hNorm
    have hGenBound := GeneratorBounds.CutBoundaryWord.AreaSample.values_bounded readU.wordArea
      cycles.1.pairing cycles.1.word_eq (fun edge _ => ⟨hVertBound edge.start, hVertBound edge.finish⟩)
    have hHandleBound (idx : Fin cycles.1.word.alphabet.count) :
        PrimitivePoint.Bounded (readU.normalArea.points idx) (dual.factor * (4 * vertexBound)) :=
      NormalFormMagnitude.NormalFormArea.bounded readU.normalArea dual
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)) hGenBound idx
    have hPairsPaid (pair : ProjectedEdgePairs.ProjectedEdgePair patch.cut.vertexLabels)
        (mem : pair ∈ cycles.1.pairing.pairs) :
        PrimitivePoint.Bounded
          (((combinedValues surfaces u pair.first.finish).sub
              (combinedValues surfaces u pair.first.start)).add
            ((combinedValues surfaces u pair.second.finish).sub
              (combinedValues surfaces u pair.second.start)))
          (cycles.2.2.wordErrorTarget coeffProfile areaBudget.rowTarget) := by
      have hRaw := sampleU.energyPairedMismatches_le_of_contactTotals contacts bank pairReq
        (hBankLe.trans (Basic.min_le_right _ _))
        (fun idx => (hExposedLe idx).trans (Basic.min_le_right _ _)) pair mem
      have hSubEq (a b : Fin patch.cut.count) :
          (combinedValues surfaces u b).sub (combinedValues surfaces u a) =
            (sampleU.energyValues b).sub (sampleU.energyValues a) := by
        rw [← hShift b, ← hShift a]
        exact sub_point_cancel _ _ _
      rw [hSubEq pair.first.start pair.first.finish, hSubEq pair.second.start pair.second.finish]
      exact hRaw
    have hRowsAcc : normSq (rowsU.area cycles.2.1 - evalU.area) < (ordFloor / 2) ^ 2 := by
      have hRaw := rowsU.area_accurate_of_pairs coeffProfile areaBudget hHandleBound hPairsPaid
      rw [hAreaEq, areaBudget.handleTarget_eq] at hRaw
      exact hRaw.trans_le (Field.divide_le_self areaBudget.positive.le (by decide))
    have hScaledIm := incrementRows_area_scale cycles surfaces s c reading rows readU rowsU
    have hNormRead : coefficientNormSq c = Norm.vector c :=
      (sumFin_congr fun j => normSq_eq_canonical (c j)).symm
    exact scaled_floor_transfer ordFloorPos hsPos (hNormRead ▸ hHi) hEvalGt hRowsAcc rfl hScaledIm

/-- Assemble the raw energy tail, A-inverse, normalized period matrix, and positivity from pure cut/chart bounds. -/
public def prepareHigherDegreeEnergy
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (ordSources : Fin g → ChartSourceFamily sourceCount)
    (capSources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length)
    (diskSources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (basisMismatch : ∀ stage (j : Fin g),
      bank.totalMismatch (chartBasisCornerValues finite closed ordSources capSources diskSources stage j) ≤
        quarterRadius 1 stage)
    (basisExposed : ∀ stage (j : Fin g) (index : Fin cycles.1.pairing.pairs.length),
      (contacts.entries.get index).contact.mismatch
        (chartBasisCornerValues finite closed ordSources capSources diskSources stage j) ≤
        quarterRadius 1 stage)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    (uniformSpan : Rational)
    (combValues : Nat → GaussianVector g → Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3)
    (combLinear : ∀ stage (c : GaussianVector g) face first last,
      combValues stage c face last - combValues stage c face first =
        sumFin fun j : Fin g => c j *
          (chartBasisCornerValues finite closed ordSources capSources diskSources stage j face last -
            chartBasisCornerValues finite closed ordSources capSources diskSources stage j face first))
    (combSpanPaid : ∀ stage (c : GaussianVector g), (∀ j, normSq (c j) ≤ 2) →
      ∀ face first last, coordinateLength (combValues stage c face last - combValues stage c face first) ≤ uniformSpan)
    (normalizedHandleEnergy : ∀ stage (c : GaussianVector g),
      NonzeroGaussianVector c → (∀ j, normSq (c j) ≤ 2) → 1 ≤ Norm.vector c →
      let sample := CachedSample.build polygon.patch (combValues stage c)
      let reserve := closedEnergyReserve ordFloor
      let reservePos := closedEnergyReserve_positive ordFloorPos
      let req := polygon.patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
      ∀ (area : WordArea.CutBoundaryWord.AreaSample cycles.1.word sample.energyValues
          (sample.energyValues polygon.patch.cut.anchor))
        (evaluated : NormalFormArea cycles.2.1.2.normal area.values),
        bank.totalMismatch (combValues stage c) ≤ min req.1.sewing.tolerance req.2.tolerance →
        (∀ idx, (contacts.entries.get idx).contact.mismatch (combValues stage c) ≤ req.2.tolerance) →
        ordFloor / 2 < (2 * evaluated.area).im / 4) :
    HigherDegreeEnergyPackage cycles count
      (chartBasisCornerValues finite closed ordSources capSources diskSources) :=
  let named := prepareChartSourceNamedPeriods finite closed ordSources capSources diskSources polygon cycles count
  let basisAt (stage : Nat) := chartBasisCornerValues finite closed ordSources capSources diskSources stage
  let amplifications : ChartPeriodAmplifications cycles :=
    prepareChartPeriodAmplifications cycles (shape polygon.patch.assembly) rfl
  let basisRates (j : Fin g) :=
    contactRates_of_totalMismatch bank (fun stage => basisAt stage j) (fun stage => basisMismatch stage j)
  let rates (j : Fin g) (chord : Fin cycles.1.word.alphabet.count) : Rational :=
    2 * (amplifications.val chord * (basisRates j).total)
  let bounds := NamedMatrix.SampleBounds.build (cycles.namedMatrices count named.weights.val named.models.val).1
    (cycles.namedMatrices count named.weights.val named.models.val).2
  let reserve := closedEnergyReserve ordFloor
  let reservePos := closedEnergyReserve_positive ordFloorPos
  let relReq := polygon.patch.prepareRelativeHandleRequests uniformSpan reserve reserve reservePos reservePos
  let dual := DualMagnitude.build cycles.2.1.2.normal.reduction
  let vertexBound := ((polygon.patch.faceIndices.length : Rational) * uniformSpan) ^ 2
  let handleMag := dual.factor * (4 * vertexBound)
  let areaBudget := HandleAreaBudget.build handleMag
    (Arithmetic.mul_nonneg_direct dual.positive.le
      (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)))
    cycles.2.1.2.pivots.length ((ordFloor / 2) ^ 2)
    (Arithmetic.pow_pos_direct (Field.div_pos_direct ordFloorPos (by decide)) 2)
  let coeffProfile := CoefficientRows.build cycles.2.2.2.val
  let pairReq := BoundaryContactRequest.build polygon.patch.assembly
    (cycles.2.2.wordErrorTarget coeffProfile areaBudget.rowTarget)
    (cycles.2.2.wordErrorTarget_positive coeffProfile areaBudget.row_positive)
  let commonTol := min (min relReq.1.sewing.tolerance relReq.2.tolerance) pairReq.tolerance
  let commonTolPos : 0 < commonTol :=
    Basic.lt_min (Basic.lt_min relReq.1.sewing.tolerance_positive relReq.2.tolerance_positive)
      pairReq.tolerance_positive
  let linScale : Rational := 2 * (g : Rational) * (g : Rational) + 1
  let floorSel := Selection.build linScale
    (add_nonneg
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le g)))
        (Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le g)))
      (by decide))
    0 (min commonTol (bank.perContactAllowance commonTol))
    (Basic.lt_min commonTolPos (bank.perContactAllowance_positive commonTolPos))
  let surfacesAt (stage : Nat) := EnergySurfaces.build polygon.patch (basisAt stage)
  let readingsAt (stage : Nat) (c : GaussianVector g) :=
    cycles.2.2.samplePrimitive cycles.2.1
      (WordArea.CutBoundaryWord.AreaSample.build cycles.1.word (combinedValues (surfacesAt stage) c)
        (combinedValues (surfacesAt stage) c polygon.patch.cut.anchor))
  let rowsAt (stage : Nat) (c : GaussianVector g) :=
    cycles.2.2.sampleIncrementRows (readingsAt stage c)
  let hChordPaid : ∀ stage (j : Fin g) (chord : Fin cycles.1.word.alphabet.count),
      let path := cycles.2.2.1.val.cycles chord
      let sewn := ((EnergySurfaces.build polygon.patch (basisAt stage)).get j).sewn
      normSq ((sewn.values path.finish - sewn.values path.start) -
        (((named.models.val j) chord).model stage).integralSample) ≤ quarterRadius (rates j chord) stage :=
    fun stage j chord => by
      have hGet : (EnergySurfaces.build polygon.patch (basisAt stage)).get j =
          CachedSample.build polygon.patch (basisAt stage j) :=
        Data.Vector.DependentVector.ofFn_get _ j
      have hJump := named.models.jump_quarter amplifications j chord
        (fun s => (ordSources j).1 s)
        (fun s r => (capSources j r).1 s)
        (fun s r => (diskSources j r).1 s)
        (fun e s => (((ordSources j).2 e).property s).2)
        (fun r e s => (((capSources j r).2 e).property s).2)
        (fun r e s => (((diskSources j r).2 e).property s).2)
        (basisRates j) (CachedSample.build polygon.patch (basisAt stage j)) stage (fun _ => rfl)
      simpa only [hGet] using hJump
  let rawEnergy := prepareNamedRawEnergyTail cycles count named.weights.val named.models.val rates named.names bounds
    floorSel.stage (ordFloor / 8) (Field.div_pos_direct ordFloorPos (by decide))
    surfacesAt readingsAt rowsAt
    (floorBound_of_normalized cycles basisAt bank contacts basisMismatch basisExposed ordFloor ordFloorPos
      uniformSpan combValues combLinear combSpanPaid normalizedHandleEnergy dual areaBudget coeffProfile
      pairReq floorSel.accurate)
    (fun stage _ j chord => hChordPaid stage j chord)
  let aBound := UniformActionBound.build named.names.val.1
  let bBound := UniformActionBound.build named.names.val.2
  let scalarFloor := rawEnergy.inverseLower bBound
  let aInverse := scalarFloor.toScalarTailSeparationCertificate.toScaledInverseCertificate
  let omega := normalize named.names.val.1 named.names.val.2 aInverse
  let synchronized := prepareTailSynchronizedQuotient named.names.val.1 named.names.val.2 scalarFloor
  {
    weights := named.weights.val
    models := named.models.val
    aMatrix := named.names.val.1
    bMatrix := named.names.val.2
    names_eq := named.names.property
    rates := rates
    bounds := bounds
    rawEnergy := rawEnergy
    norm := {
      aBound := aBound
      bBound := bBound
      scalarFloor := scalarFloor
      aInverse := aInverse
      omega := omega
      omega_eq := rfl
      synchronized := synchronized
    }
    chordPaid := hChordPaid
  }

end Purelib.Curves.Superelliptic.Periods.HigherDegree
