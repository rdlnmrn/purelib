module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Selection
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapWedgeDepths
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeEndStage
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Single-pass stage-independent pre-stage schedule for fixed-slope outer-fan dyadic wedges -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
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
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open Purelib.Curves.Superelliptic.Curve.RowPolynomials (BoundaryPrimitive)

/-- Pure 0-binder nominal bundle of all stage-independent pre-stage clocks for outer-fan dyadic wedges. -/
public structure OuterFanWedgeSchedule where
  /-- Common stage-independent dyadic step scale bounding both cap and ordinary step quadrances. -/
  stepScale : Rational
  /-- Nonnegativity of `stepScale`. -/
  stepScaleNonneg : 0 ≤ stepScale
  /-- Stage-independent ordinary reciprocal tolerance ceiling. -/
  ordTol : Rational
  /-- Positivity of `ordTol`. -/
  ordTolPos : 0 < ordTol
  /-- Stage-independent fixed-slope cap primitive depth floor. -/
  capDepth : Nat
  /-- Stage-independent cap observation stage paying all outer-fan endpoint gaps. -/
  endStage : Nat

section OuterFanWedgeClocks

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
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

set_option cleanup.letToHave false in
/-- Compute all stage-independent pre-stage clocks for outer-fan dyadic wedges in one pass. -/
public def prepareOuterFanWedgeSchedule (banks : caps.CornerBanks)
    (target : Rational) (targetPos : 0 < target) : OuterFanWedgeSchedule :=
  let ordStep := finMaxRat3 (n1 := prepared.faces.regulars.length)
    (n2 := fun cell => (coordinates.get cell).count)
    (n3 := fun _ _ => sheets)
    0 fun cell r s =>
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            firstRows boxO bnds.inverseUpper * boxO.diagonalSq)
          (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            lastRows boxO bnds.inverseUpper * boxO.diagonalSq)
  let capStep := finMaxRat 0 fun hole : Fin prepared.faces.holes.length =>
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    capPairSlope frame firstRows lastRows branch * maxOuterSecantSq saved
  let stepScale := max capStep ordStep
  have stepNonneg : 0 ≤ stepScale := (floor_le_finMaxRat 0 _).trans (Basic.le_max_left _ _)
  let lin := outerFanWedgeLinTarget stepScale target targetPos
  have allowPos : 0 < 2 * lin.val := outerFanWedge_two_mul_lin_pos stepScale target targetPos
  let reqL := prepareOuterFanRequirements frame saved models firstRows (2 * lin.val) allowPos
  let reqR := prepareOuterFanRequirements frame saved models lastRows (2 * lin.val) allowPos
  let endStage := finMaxNat 0 fun hole : Fin prepared.faces.holes.length =>
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    @preparedCap_outerFanEndStage sheets curve neighborhoods higher original frame.domains prepared.faces
      prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
      realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
      (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
      fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
      (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
      caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
      (caps.counts.size_eq hole).symm (caps.get hole) (banks.get hole)
      (capPairSlope frame firstRows lastRows branch) (frame.get branch).support.cap.box.diagonalSq target targetPos
  ⟨stepScale, stepNonneg, min reqL.ordTol reqR.ordTol, Basic.lt_min reqL.ordTolPos reqR.ordTolPos,
    max reqL.capDepthFloor reqR.capDepthFloor, endStage⟩

set_option cleanup.letToHave false in
/-- Complete specification of every component of `prepareOuterFanWedgeSchedule`. -/
public theorem prepareOuterFanWedgeSchedule_spec (banks : caps.CornerBanks)
    (target : Rational) (targetPos : 0 < target) :
    let sch := prepareOuterFanWedgeSchedule frame saved caps models firstRows lastRows banks target targetPos
    let lin := outerFanWedgeLinTarget sch.stepScale target targetPos
    let allowPos : 0 < 2 * lin.val := outerFanWedge_two_mul_lin_pos sch.stepScale target targetPos
    (∀ hole : Fin prepared.faces.holes.length,
      capPairSlope frame firstRows lastRows (prepared.faces.holes[hole.val]'hole.isLt).index *
        maxOuterSecantSq saved ≤ sch.stepScale) ∧
    (∀ cell r s,
      let savedModel := (((models.get cell).get r).get s).2.val
      let boxO := savedModel.aligned.domain.2.val
      let bnds := BoundaryPrimitive.prepareDerivativeBounds savedModel
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        firstRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ sch.stepScale ∧
      2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        lastRows boxO bnds.inverseUpper * boxO.diagonalSq ≤ sch.stepScale) ∧
    (sch.ordTol ≤ (prepareOuterFanRequirements frame saved models firstRows (2 * lin.val) allowPos).ordTol ∧
      sch.ordTol ≤ (prepareOuterFanRequirements frame saved models lastRows (2 * lin.val) allowPos).ordTol) ∧
    ((prepareOuterFanRequirements frame saved models firstRows (2 * lin.val) allowPos).capDepthFloor ≤ sch.capDepth ∧
      (prepareOuterFanRequirements frame saved models lastRows (2 * lin.val) allowPos).capDepthFloor ≤ sch.capDepth) ∧
    (∀ (capFamily : Fin caps.counts.count)
      (index : Fin (saved.2.2.get
        (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
      (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
      let hole := Fin.cast caps.counts.count_eq capFamily
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      @preparedCap_outerFanEdge_endStage sheets curve neighborhoods higher original frame.domains prepared.faces
        prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
        realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
        (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
        fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
        (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
        caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
        (caps.counts.size_eq hole).symm (caps.get hole) (banks.get hole) index fan
        (capPairSlope frame firstRows lastRows branch) (frame.get branch).support.cap.box.diagonalSq target targetPos ≤
        sch.endStage) := by
  intro sch lin allowPos
  refine ⟨fun hole => (le_finMaxRat 0 _ hole).trans (Basic.le_max_left _ _),
    fun cell r s => ?_,
    ⟨Basic.min_le_left _ _, Basic.min_le_right _ _⟩,
    ⟨Data.Nat.Order.le_max_left _ _, Data.Nat.Order.le_max_right _ _⟩,
    fun capFamily index fan => ?_⟩
  · intro savedModel boxO bnds
    have hMax :
        max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
              firstRows boxO bnds.inverseUpper * boxO.diagonalSq)
            (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
              lastRows boxO bnds.inverseUpper * boxO.diagonalSq) ≤ sch.stepScale := by
      dsimp only [sch, prepareOuterFanWedgeSchedule]
      exact (le_finMaxRat3 (n1 := prepared.faces.regulars.length)
        (n2 := fun c => (coordinates.get c).count) (n3 := fun _ _ => sheets) 0
        (fun c row sh =>
          let sm := (((models.get c).get row).get sh).2.val
          let bx := sm.aligned.domain.2.val
          let bn := BoundaryPrimitive.prepareDerivativeBounds sm
          max (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                firstRows bx bn.inverseUpper * bx.diagonalSq)
              (2 * BoundaryPrimitive.valueCeiling (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
                lastRows bx bn.inverseUpper * bx.diagonalSq))
        cell r s).trans (Basic.le_max_right _ _)
    exact ⟨(Basic.le_max_left _ _).trans hMax, (Basic.le_max_right _ _).trans hMax⟩
  · intro hole branch
    have hHoleLe :
        @preparedCap_outerFanEndStage sheets curve neighborhoods higher original frame.domains prepared.faces
          prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
          realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
          (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
          fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
          (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
          caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
          (caps.counts.size_eq hole).symm (caps.get hole) (banks.get hole)
          (capPairSlope frame firstRows lastRows branch) (frame.get branch).support.cap.box.diagonalSq
          target targetPos ≤
        sch.endStage := by
      dsimp only [sch, prepareOuterFanWedgeSchedule]
      exact le_finMaxNat 0 (fun h : Fin prepared.faces.holes.length =>
        let br := (prepared.faces.holes[h.val]'h.isLt).index
        @preparedCap_outerFanEndStage sheets curve neighborhoods higher original frame.domains prepared.faces
          prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 h realized.sewn.2
          realized.vertices realized.identified (saved.2.1.get h) (saved.2.2.get h).continuations
          (saved.2.2.get h).lift (saved.2.2.get h).packet.1 fine.1 fine.2.val fineRealized.sewn.1
          fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get h).packet.2 start requested (squareAt h)
          (saved.2.2.get h).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
          caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm h) (saved.2.2.get h).geometry
          (caps.counts.size_eq h).symm (caps.get h) (banks.get h)
          (capPairSlope frame firstRows lastRows br) (frame.get br).support.cap.box.diagonalSq target targetPos) hole
    exact (@preparedCap_outerFanEdge_endStage_le sheets curve neighborhoods higher original frame.domains prepared.faces
      prepared.frames prepared.edges prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2
      realized.vertices realized.identified (saved.2.1.get hole) (saved.2.2.get hole).continuations
      (saved.2.2.get hole).lift (saved.2.2.get hole).packet.1 fine.1 fine.2.val fineRealized.sewn.1
      fineRealized.sewn.2 fineRealized.vertices (saved.2.2.get hole).packet.2 start requested (squareAt hole)
      (saved.2.2.get hole).overlaps fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total
      caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole).geometry
      (caps.counts.size_eq hole).symm (caps.get hole) (banks.get hole) index fan
      (capPairSlope frame firstRows lastRows branch) (frame.get branch).support.cap.box.diagonalSq
      target targetPos).trans hHoleLe

end OuterFanWedgeClocks

end Purelib.Curves.Superelliptic.Periods.HigherDegree
