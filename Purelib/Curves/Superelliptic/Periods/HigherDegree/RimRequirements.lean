module

import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanRequirements
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimCoefficient
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Non-circular pre-stage ordinary tolerance and disk model depth for infinity rim contacts -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (boundaryTangentBound)

set_option genInjectivity false in
/-- Infinity-disk reading and model quarter-radius targets derived from `coefficientBound`. -/
public structure RimReadingTargets where
  /-- Reading comparison target `coefficientBound / 16`. -/
  readingTarget : Rational
  /-- Positivity of `readingTarget`. -/
  readingTargetPos : 0 < readingTarget
  /-- Disk model / reading quarter-radius target `coefficientBound / 32`. -/
  modelTarget : Rational
  /-- Positivity of `modelTarget`. -/
  modelTargetPos : 0 < modelTarget

set_option genInjectivity false in
/-- Positive coefficient, word and ordinary leaf-tolerance budgets for infinity-rim contacts. -/
public structure RimBudgets where
  /-- Target coefficient discrepancy `coefficientBound` paying the linear word term. -/
  coefficientBound : Rational
  /-- Positivity of `coefficientBound`. -/
  coefficientBoundPos : 0 < coefficientBound
  /-- Word quartic/residual target `allowance / 8`. -/
  wordTarget : Rational
  /-- Positivity of `wordTarget`. -/
  wordTargetPos : 0 < wordTarget
  /-- Ordinary leaf tolerance ceiling. -/
  ordTol : Rational
  /-- Positivity of `ordTol`. -/
  ordTolPos : 0 < ordTol

set_option genInjectivity false in
/-- Pre-stage infinity-rim contact requirements for one differential row family. -/
public structure RimRequirements where
  /-- Uniform upper bound on `8 * (movementRate saved source)^2`. -/
  sourceScale : Rational
  /-- Uniform upper bound on `hostReciprocalVariation rows models cell host`. -/
  varBound : Rational
  /-- Uniform tangent bound `boundaryTangentBound saved`. -/
  tanBound : Rational
  /-- Positive coefficient, word and ordinary tolerance budgets. -/
  budgets : RimBudgets
  /-- Infinity-disk reading and model quarter-radius targets. -/
  reading : RimReadingTargets
  /-- Uniform infinity-disk model depth floor covering every component. -/
  diskModelFloor : Nat

/-- Target coefficient discrepancy `coefficientBound` paying the linear word term. -/
public abbrev RimRequirements.coefficientBound (r : RimRequirements) : Rational := r.budgets.coefficientBound
/-- Positivity of `coefficientBound`. -/
public theorem RimRequirements.coefficientBoundPos (r : RimRequirements) : 0 < r.coefficientBound :=
  r.budgets.coefficientBoundPos
/-- Word quartic/residual target `allowance / 8`. -/
public abbrev RimRequirements.wordTarget (r : RimRequirements) : Rational := r.budgets.wordTarget
/-- Positivity of `wordTarget`. -/
public theorem RimRequirements.wordTargetPos (r : RimRequirements) : 0 < r.wordTarget :=
  r.budgets.wordTargetPos
/-- Ordinary leaf tolerance ceiling. -/
public abbrev RimRequirements.ordTol (r : RimRequirements) : Rational := r.budgets.ordTol
/-- Positivity of `ordTol`. -/
public theorem RimRequirements.ordTolPos (r : RimRequirements) : 0 < r.ordTol :=
  r.budgets.ordTolPos

/-- Reading comparison target `coefficientBound / 16`. -/
@[expose] public def RimRequirements.readingTarget (r : RimRequirements) : Rational := r.reading.readingTarget
/-- Positivity of `readingTarget`. -/
public theorem RimRequirements.readingTargetPos (r : RimRequirements) : 0 < r.readingTarget :=
  r.reading.readingTargetPos
/-- Disk model / reading quarter-radius target `coefficientBound / 32`. -/
@[expose] public def RimRequirements.modelTarget (r : RimRequirements) : Rational := r.reading.modelTarget
/-- Positivity of `modelTarget`. -/
public theorem RimRequirements.modelTargetPos (r : RimRequirements) : 0 < r.modelTarget :=
  r.reading.modelTargetPos

/-- Positivity of `16` in `Rational`. -/
public theorem pos16 : (0 : Rational) < 16 := by decide +kernel

/-- Build `RimRequirements` from its three scalar ceilings and infinity model floor. -/
@[expose] public def rimRequirementsOfScalars
    (sourceScale varBound tanBound allowance : Rational) (allowancePos : 0 < allowance)
    (diskModelFloor : Nat) : RimRequirements :=
  let wordBound := allowance / 4
  let wordBoundPos : 0 < wordBound := Field.div_pos_direct allowancePos (by decide)
  let wordTarget := wordBound / 2
  let wordTargetPos : 0 < wordTarget := Field.div_pos_direct wordBoundPos (by decide)
  let sSource := max 1 sourceScale
  let sSourcePos : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let coeffBound := wordTarget / (4 * sSource)
  let coeffBoundPos : 0 < coeffBound :=
    Field.div_pos_direct wordTargetPos (Arithmetic.mul_pos_direct (by decide) sSourcePos)
  let sVar := max 1 varBound
  let sTan := max 1 tanBound
  let sVarPos : (0 : Rational) < sVar := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let sTanPos : (0 : Rational) < sTan := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  let ordTol := (coeffBound / 4) / (4 * sVar * sTan)
  let ordTolPos : 0 < ordTol :=
    Field.div_pos_direct (Field.div_pos_direct coeffBoundPos (by decide))
      (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) sVarPos) sTanPos)
  let readingTarget := coeffBound / 16
  let readingTargetPos : 0 < readingTarget := Field.div_pos_direct coeffBoundPos pos16
  let modelTarget := coeffBound / 32
  let modelTargetPos : 0 < modelTarget := Field.div_pos_direct coeffBoundPos pos32
  ⟨sourceScale, varBound, tanBound, ⟨coeffBound, coeffBoundPos, wordTarget, wordTargetPos, ordTol, ordTolPos⟩,
    ⟨readingTarget, readingTargetPos, modelTarget, modelTargetPos⟩, diskModelFloor⟩

/-- Scalar algebraic bound: the combined host, reading, model, and observation gaps are at most `coefficientBound`. -/
public theorem rim_coefficient_budget_le
    {sourceScale varBound tanBound allowance var tan ordTol modelErr readErr : Rational}
    (allowancePos : 0 < allowance) (diskModelFloor : Nat)
    (varLe : var ≤ varBound)
    (tanNonneg : 0 ≤ tan) (tanLe : tan ≤ tanBound)
    (ordPos : 0 < ordTol)
    (ordLe : ordTol ≤
      (rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskModelFloor).ordTol)
    (modelLe : modelErr ≤
      (rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskModelFloor).modelTarget)
    (readLe : readErr ≤
      (rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskModelFloor).modelTarget) :
    let req := rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskModelFloor
    2 * (var * (2 * (ordTol + req.ordTol)) * tan + 2 * (req.readingTarget + (modelErr + readErr))) ≤
      req.coefficientBound := by
  intro req
  let sVar := max 1 varBound
  let sTan := max 1 tanBound
  have sVarPos : (0 : Rational) < sVar := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have sTanPos : (0 : Rational) < sTan := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have denomPos : (0 : Rational) < 4 * sVar * sTan :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) sVarPos) sTanPos
  have sumLe : 2 * (ordTol + req.ordTol) ≤ 4 * req.ordTol := by
    have h1 := Arithmetic.add_le_add_direct ordLe (Basic.le_refl req.ordTol)
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)
    exact h2.trans_eq (by ring1)
  have ordNonneg : 0 ≤ 2 * (ordTol + req.ordTol) :=
    Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct ordPos req.ordTolPos.le).le
  have varLeS : var ≤ sVar := varLe.trans (Basic.le_max_right _ _)
  have tanLeS : tan ≤ sTan := tanLe.trans (Basic.le_max_right _ _)
  have hostMid : var * (2 * (ordTol + req.ordTol)) * tan ≤ sVar * (4 * req.ordTol) * sTan :=
    Arithmetic.mul_le_mul_direct
      (Arithmetic.mul_le_mul_direct varLeS sumLe ordNonneg sVarPos.le)
      tanLeS tanNonneg
      (Arithmetic.mul_nonneg_direct sVarPos.le (Arithmetic.mul_nonneg_direct (by decide) req.ordTolPos.le))
  have hostEq : sVar * (4 * req.ordTol) * sTan = req.coefficientBound / 4 := by
    have cancel := Rat.Fraction.Field.div_mul_cancel_of_ne (req.coefficientBound / 4) (4 * sVar * sTan) denomPos.ne'
    calc
      sVar * (4 * req.ordTol) * sTan = req.ordTol * (4 * sVar * sTan) := by ring1
      _ = req.coefficientBound / 4 := cancel
  have hostBound : var * (2 * (ordTol + req.ordTol)) * tan ≤ req.coefficientBound / 4 :=
    hostMid.trans_eq hostEq
  have innerBound : req.readingTarget + (modelErr + readErr) ≤ req.coefficientBound / 8 := by
    have h1 := Arithmetic.add_le_add_direct (Basic.le_refl req.readingTarget)
      (Arithmetic.add_le_add_direct modelLe readLe)
    refine h1.trans_eq ?_
    change req.coefficientBound / 16 + (req.coefficientBound / 32 + req.coefficientBound / 32) =
      req.coefficientBound / 8
    have h16 := Rat.Fraction.Field.div_mul_cancel_of_ne req.coefficientBound 16 pos16.ne'
    have h32 := Rat.Fraction.Field.div_mul_cancel_of_ne req.coefficientBound 32 pos32.ne'
    have h8 := Rat.Fraction.Field.div_mul_cancel_of_ne req.coefficientBound 8 (by decide : (8 : Rational) ≠ 0)
    apply Rat.Fraction.Field.mul_right_cancel_of_ne pos32.ne'
    calc
      (req.coefficientBound / 16 + (req.coefficientBound / 32 + req.coefficientBound / 32)) * 32 =
          (req.coefficientBound / 16) * 16 * 2 + (req.coefficientBound / 32) * 32 +
            (req.coefficientBound / 32) * 32 := by ring1
      _ = req.coefficientBound * 2 + req.coefficientBound + req.coefficientBound := by rw [h16, h32]
      _ = req.coefficientBound * 4 := by ring1
      _ = (req.coefficientBound / 8) * 8 * 4 := by rw [h8]
      _ = (req.coefficientBound / 8) * 32 := by ring1
  have totalLe := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct hostBound
      (Arithmetic.mul_le_mul_of_nonneg_left_direct innerBound (by decide : (0 : Rational) ≤ 2)))
    (by decide : (0 : Rational) ≤ 2)
  refine totalLe.trans_eq ?_
  have h4 := Rat.Fraction.Field.div_mul_cancel_of_ne req.coefficientBound 4 (by decide : (4 : Rational) ≠ 0)
  have h8 := Rat.Fraction.Field.div_mul_cancel_of_ne req.coefficientBound 8 (by decide : (8 : Rational) ≠ 0)
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (by decide : (4 : Rational) ≠ 0)
  calc
    2 * (req.coefficientBound / 4 + 2 * (req.coefficientBound / 8)) * 4 =
        (req.coefficientBound / 4) * 4 * 2 + (req.coefficientBound / 8) * 8 * 2 := by ring1
    _ = req.coefficientBound * 2 + req.coefficientBound * 2 := by rw [h4, h8]
    _ = req.coefficientBound * 4 := by ring1

/-- Scalar algebraic bound: the word linear term plus `wordTarget` is at most `allowance / 4`. -/
public theorem rim_word_budget_le
    {sourceScale varBound tanBound allowance scale widthSq : Rational}
    (allowancePos : 0 < allowance) (diskModelFloor : Nat)
    (scaleLe : scale ≤ sourceScale) (widthNonneg : 0 ≤ widthSq) (widthLe : widthSq ≤ 1) :
    let req := rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskModelFloor
    (4 * req.coefficientBound * scale) * widthSq + req.wordTarget ≤ allowance / 4 := by
  intro req
  let sSource := max 1 sourceScale
  have sSourcePos : (0 : Rational) < sSource := (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)
  have denomPos : (0 : Rational) < 4 * sSource := Arithmetic.mul_pos_direct (by decide) sSourcePos
  have coeffPos : 0 ≤ 4 * req.coefficientBound :=
    Arithmetic.mul_nonneg_direct (by decide) req.coefficientBoundPos.le
  have scaleLeS : scale ≤ sSource := scaleLe.trans (Basic.le_max_right _ _)
  have linLe : 4 * req.coefficientBound * scale ≤ 4 * req.coefficientBound * sSource :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct scaleLeS coeffPos
  have linEq : 4 * req.coefficientBound * sSource = req.wordTarget := by
    have cancel := Rat.Fraction.Field.div_mul_cancel_of_ne req.wordTarget (4 * sSource) denomPos.ne'
    calc
      4 * req.coefficientBound * sSource = req.coefficientBound * (4 * sSource) := by ring1
      _ = req.wordTarget := cancel
  have prodLe : (4 * req.coefficientBound * scale) * widthSq ≤ req.wordTarget * 1 :=
    Arithmetic.mul_le_mul_direct (linLe.trans_eq linEq) widthLe widthNonneg req.wordTargetPos.le
  have prodLe' : (4 * req.coefficientBound * scale) * widthSq ≤ req.wordTarget :=
    prodLe.trans_eq (by ring1)
  exact (Arithmetic.add_le_add_direct prodLe' (Basic.le_refl req.wordTarget)).trans_eq
    (half_add_half (allowance / 4))

/-- Compute uniform non-circular infinity-rim requirements for one differential row family. -/
public def prepareRimRequirements {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance) : RimRequirements :=
  let sourceScale := maxRimSourceScale saved
  let varBound := maxHostVariation rows models
  let tanBound := boundaryTangentBound saved
  let base := rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos 0
  let retained := prepareReciprocals charts rows 3
  let diskFloor := finMaxNat 0 fun comp : Fin prepared.components.components.length =>
    (Selection.build (retained.modelScale comp) (retained.modelScale_nonnegative comp) 0
      base.modelTarget base.modelTargetPos).stage
  rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos diskFloor

/-- `prepareRimRequirements` agrees with `rimRequirementsOfScalars` at its own `diskModelFloor`. -/
public theorem prepareRimRequirements_eq {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance) :
    prepareRimRequirements charts saved models rows allowance allowancePos =
      rimRequirementsOfScalars (maxRimSourceScale saved) (maxHostVariation rows models)
        (boundaryTangentBound saved) allowance allowancePos
        (prepareRimRequirements charts saved models rows allowance allowancePos).diskModelFloor := by
  rfl

/-- At any disk model stage at or above `diskModelFloor`, every component's model error is at most `modelTarget`. -/
public theorem rimRequirements_modelError_le {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth}
    {ordinaryCoordinates : Coordinates fine}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : BranchGrid.PuncturedFaces.CellMeshes.InverseSources cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (allowance : Rational) (allowancePos : 0 < allowance)
    (comp : Fin prepared.components.components.length) {modelStage : Nat}
    (stageGe : (prepareRimRequirements charts saved models rows allowance allowancePos).diskModelFloor ≤ modelStage) :
    quarterRadius ((prepareReciprocals charts rows 3).modelScale comp) modelStage ≤
      (prepareRimRequirements charts saved models rows allowance allowancePos).modelTarget := by
  let sourceScale := maxRimSourceScale saved
  let varBound := maxHostVariation rows models
  let tanBound := boundaryTangentBound saved
  let base := rimRequirementsOfScalars sourceScale varBound tanBound allowance allowancePos 0
  let retained := prepareReciprocals charts rows 3
  let sel := Selection.build (retained.modelScale comp) (retained.modelScale_nonnegative comp) 0
    base.modelTarget base.modelTargetPos
  have compGe : sel.stage ≤ modelStage :=
    (le_finMaxNat 0 (fun c =>
      (Selection.build (retained.modelScale c) (retained.modelScale_nonnegative c) 0
        base.modelTarget base.modelTargetPos).stage) comp).trans stageGe
  exact (sel.later_accurate compGe).le

end Purelib.Curves.Superelliptic.Periods.HigherDegree
