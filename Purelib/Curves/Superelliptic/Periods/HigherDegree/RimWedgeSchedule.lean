module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanTargets
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimBridge
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimRequirements
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Stage-independent pre-stage schedule for infinity-rim dyadic wedges -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

set_option genInjectivity false in
/-- Pure 0-binder nominal bundle of stage-independent pre-stage clocks for infinity-rim dyadic wedges. -/
public structure RimWedgeSchedule where
  /-- Common stage-independent dyadic step scale bounding both infinity-disk and ordinary step quadrances. -/
  stepScale : Rational
  /-- Nonnegativity of `stepScale`. -/
  stepScaleNonneg : 0 ≤ stepScale
  /-- Ordinary leaf tolerance ceiling paying both differential rows. -/
  ordTol : Rational
  /-- Positivity of `ordTol`. -/
  ordTolPos : 0 < ordTol
  /-- Infinity-disk model stage floor paying both differential rows. -/
  diskModelFloor : Nat
  /-- Infinity-disk observation stage paying all rim endpoint approximation gaps. -/
  diskObsStage : Nat

set_option cleanup.letToHave false in
/-- Compute all stage-independent pre-stage clocks for infinity-rim dyadic wedges in one pass,
without touching `Collars`, `Caps`, or `Perimeter` types. -/
public def prepareRimWedgeSchedule
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {bank : BranchGrid neighborhoods higher} {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine} {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (compCount : Nat) (wordLen : Fin compCount → Nat)
    (chartAt : Fin compCount → Fin prepared.components.components.length)
    (rimParam : (c : Fin compCount) → Fin (wordLen c) → GeometricApproximation)
    (target : Rational) (targetPos : 0 < target) : RimWedgeSchedule :=
  let ordStep := finMaxRat3 (n1 := faces.regulars.length)
    (n2 := fun cell => (ordinaryCoordinates.get cell).count)
    (n3 := fun _ _ => sheets)
    0 fun cell r s =>
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            firstRows boxO bnds.inverseUpper * boxO.diagonalSq)
          (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            lastRows boxO bnds.inverseUpper * boxO.diagonalSq)
  let diskStep := uniformDiskSlope charts * (maxRimSourceScale saved + 1)
  let stepScale := max 0 (max diskStep ordStep)
  have stepNonneg : 0 ≤ stepScale := Basic.le_max_left 0 _
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  have allowPos : 0 < 4 * lin.val := Arithmetic.mul_pos_direct (by decide) lin.property
  let reqL := prepareRimRequirements charts saved models firstRows (4 * lin.val) allowPos
  let reqR := prepareRimRequirements charts saved models lastRows (4 * lin.val) allowPos
  let firstRet := prepareReciprocals charts firstRows 3
  let obsStage := finMaxNat 0 fun c : Fin compCount =>
    let chart := chartAt c
    let endT := outerFanEndGapTarget (uniformDiskSlope charts) (firstRet.seed chart).domain.diagonalSq
      target targetPos
    have hQPos : 0 < endT.val / 4 := Field.div_pos_direct endT.property (by decide)
    finMaxNat 0 fun p : Fin (wordLen c) =>
      let param := rimParam c p
      (Selection.build param.errorScale param.errorScale_nonneg 0 (endT.val / 4) hQPos).stage
  ⟨stepScale, stepNonneg, min reqL.ordTol reqR.ordTol, Basic.lt_min reqL.ordTolPos reqR.ordTolPos,
    max reqL.diskModelFloor reqR.diskModelFloor, obsStage⟩

set_option cleanup.letToHave false in
/-- Complete specification of every component of `prepareRimWedgeSchedule`. -/
public theorem prepareRimWedgeSchedule_spec
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {bank : BranchGrid neighborhoods higher} {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine} {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (compCount : Nat) (wordLen : Fin compCount → Nat)
    (chartAt : Fin compCount → Fin prepared.components.components.length)
    (rimParam : (c : Fin compCount) → Fin (wordLen c) → GeometricApproximation)
    (target : Rational) (targetPos : 0 < target) :
    let sch := prepareRimWedgeSchedule charts saved models firstRows lastRows compCount wordLen
      chartAt rimParam target targetPos
    let lin := outerFanWedgeLinTarget sch.stepScale target targetPos
    let allowPos : 0 < 4 * lin.val := Arithmetic.mul_pos_direct (by decide) lin.property
    uniformDiskSlope charts * (maxRimSourceScale saved + 1) ≤ sch.stepScale ∧
    (∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ sch.stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ sch.stepScale) ∧
    (sch.ordTol ≤ (prepareRimRequirements charts saved models firstRows (4 * lin.val) allowPos).ordTol ∧
      sch.ordTol ≤ (prepareRimRequirements charts saved models lastRows (4 * lin.val) allowPos).ordTol) ∧
    ((prepareRimRequirements charts saved models firstRows (4 * lin.val) allowPos).diskModelFloor ≤
        sch.diskModelFloor ∧
      (prepareRimRequirements charts saved models lastRows (4 * lin.val) allowPos).diskModelFloor ≤
        sch.diskModelFloor) ∧
    (∀ (c : Fin compCount) (p : Fin (wordLen c)) (obsStage : Nat),
      sch.diskObsStage ≤ obsStage →
      let boxS := ((prepareReciprocals charts firstRows 3).seed (chartAt c)).domain
      quarterRadius (rimParam c p).errorScale obsStage ≤
        (outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos).val / 4) := by
  intro sch lin allowPos
  refine ⟨(Basic.le_max_left _ _).trans (Basic.le_max_right 0 _),
    fun cell r s => ?_,
    ⟨Basic.min_le_left _ _, Basic.min_le_right _ _⟩,
    ⟨Data.Nat.Order.le_max_left _ _, Data.Nat.Order.le_max_right _ _⟩,
    fun c p obsStage hObs => ?_⟩
  · intro savedModel boxO bnds
    have hMax :
        max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
              firstRows boxO bnds.inverseUpper * boxO.diagonalSq)
            (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
              lastRows boxO bnds.inverseUpper * boxO.diagonalSq) ≤ sch.stepScale := by
      dsimp only [sch, prepareRimWedgeSchedule]
      exact ((le_finMaxRat3 (n1 := faces.regulars.length)
        (n2 := fun cl => (ordinaryCoordinates.get cl).count) (n3 := fun _ _ => sheets) 0
        (fun cl row sh =>
          let sm := (((models.get cl).get row).get sh).2.val
          let bx := sm.aligned.domain.2.val
          let bn := BoundaryPrimitive.prepareDerivativeBounds sm
          max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                firstRows bx bn.inverseUpper * bx.diagonalSq)
              (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                lastRows bx bn.inverseUpper * bx.diagonalSq))
        cell r s).trans (Basic.le_max_right _ _)).trans (Basic.le_max_right 0 _)
    exact ⟨(Basic.le_max_left _ _).trans hMax, (Basic.le_max_right _ _).trans hMax⟩
  · intro boxS
    let endT := outerFanEndGapTarget (uniformDiskSlope charts) boxS.diagonalSq target targetPos
    have hQPos : 0 < endT.val / 4 := Field.div_pos_direct endT.property (by decide)
    let sel := Selection.build (rimParam c p).errorScale (rimParam c p).errorScale_nonneg 0 (endT.val / 4) hQPos
    have hSelLe : sel.stage ≤ sch.diskObsStage :=
      (le_finMaxNat 0 (fun q : Fin (wordLen c) =>
        (Selection.build (rimParam c q).errorScale (rimParam c q).errorScale_nonneg 0 (endT.val / 4) hQPos).stage)
        p).trans
      (le_finMaxNat 0 (fun comp : Fin compCount =>
        let ch := chartAt comp
        let eT := outerFanEndGapTarget (uniformDiskSlope charts)
          ((prepareReciprocals charts firstRows 3).seed ch).domain.diagonalSq target targetPos
        have hQP : 0 < eT.val / 4 := Field.div_pos_direct eT.property (by decide)
        finMaxNat 0 fun q : Fin (wordLen comp) =>
          (Selection.build (rimParam comp q).errorScale (rimParam comp q).errorScale_nonneg 0 (eT.val / 4) hQP).stage)
        c)
    exact (quarterRadius_antitone (rimParam c p).errorScale_nonneg (hSelLe.trans hObs)).trans
      (sel.allowance_eq.symm.trans_le sel.accurate.le)


end Purelib.Curves.Superelliptic.Periods.HigherDegree
