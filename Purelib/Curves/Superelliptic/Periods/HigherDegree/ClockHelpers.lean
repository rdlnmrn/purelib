module

import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.PathModel
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners.Restaging
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveRefinement
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Monotone clock, finite minimum, rational scaling, and chart-source helpers -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_le_scale quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveRefinement (ContactRate ContactRates)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (PuncturedFaces)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)

/-- Turn an arbitrary `Nat → Nat` schedule into a monotone clock bounded below by both `id` and `raw`. -/
public def makeMonotone (raw : Nat → Nat) : Nat → Nat
  | 0 => raw 0
  | n + 1 => max (makeMonotone raw n) (max (n + 1) (raw (n + 1)))

/-- Every stage of `makeMonotone raw` is at least `raw stage`. -/
public theorem raw_le_makeMonotone (raw : Nat → Nat) : ∀ n, raw n ≤ makeMonotone raw n
  | 0 => Nat.le_refl _
  | _ + 1 => (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)

/-- Every stage of `makeMonotone raw` is at least the stage index itself. -/
public theorem self_le_makeMonotone (raw : Nat → Nat) : ∀ n, n ≤ makeMonotone raw n
  | 0 => Nat.zero_le _
  | _ + 1 => (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)

/-- `makeMonotone raw` is monotone in the stage index. -/
public theorem makeMonotone_mono (raw : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    makeMonotone raw a ≤ makeMonotone raw b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.Order.le_max_left _ _)

/-- Structural doubling loop scaling a positive rational `x < 2` up into `[1/2, 2)`. -/
private def scaleUpIntoHalfTwo (M : Rational) (hM : 0 < M) :
    (fuel : Nat) → (s : Rational) → 0 < s → s ^ 2 * M < 2 →
    (1 / 2 : Rational) ≤ (2 : Rational) ^ (2 * fuel) * (s ^ 2 * M) →
    { t : Rational // 0 < t ∧ (1 / 2 : Rational) ≤ t ^ 2 * M ∧ t ^ 2 * M < 2 }
  | 0, s, hs, hLt, hReach =>
    ⟨s, hs, (show (2 : Rational) ^ (2 * 0) * (s ^ 2 * M) = s ^ 2 * M by ring1) ▸ hReach, hLt⟩
  | fuel + 1, s, hs, hLt, hReach =>
    if hGe : (1 / 2 : Rational) ≤ s ^ 2 * M then
      ⟨s, hs, hGe, hLt⟩
    else
      have hSmall : s ^ 2 * M < 1 / 2 := lt_of_not_ge hGe
      have hNextPos : 0 < 2 * s := Arithmetic.mul_pos_direct (by decide) hs
      have hNextSq : (2 * s) ^ 2 * M = 4 * (s ^ 2 * M) := by ring1
      have hFourHalf : (4 : Rational) * (1 / 2 : Rational) = 2 := by decide +kernel
      have hNextLt : (2 * s) ^ 2 * M < 2 := by
        rw [hNextSq]
        exact (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4) hSmall).trans_eq hFourHalf
      have hNextReach : (1 / 2 : Rational) ≤ (2 : Rational) ^ (2 * fuel) * ((2 * s) ^ 2 * M) := by
        have hEq : (2 : Rational) ^ (2 * (fuel + 1)) * (s ^ 2 * M) =
            (2 : Rational) ^ (2 * fuel) * ((2 * s) ^ 2 * M) := by
          have hPow : (2 : Rational) ^ (2 * (fuel + 1)) = (2 : Rational) ^ (2 * fuel) * 4 := by
            rw [show 2 * (fuel + 1) = 2 * fuel + 2 by omega, pow_add]
            exact congrArg ((2 : Rational) ^ (2 * fuel) * ·) (by decide +kernel)
          rw [hPow, hNextSq]
          ring1
        exact hReach.trans_eq hEq
      scaleUpIntoHalfTwo M hM fuel (2 * s) hNextPos hNextLt hNextReach

/-- Quarter-radius identity `((1/2)^k)^2 * M = quarterRadius M k`. -/
private theorem half_pow_sq_mul (M : Rational) (k : Nat) :
    ((1 / 2 : Rational) ^ k) ^ 2 * M = quarterRadius M k := by
  rw [quarterRadius_eq_mul_pow]
  have hHalfSq : (1 / 2 : Rational) ^ 2 = 1 / 4 := by decide +kernel
  have hPow : ((1 / 2 : Rational) ^ k) ^ 2 = (1 / 4 : Rational) ^ k := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        ((1 / 2 : Rational) ^ k * (1 / 2)) ^ 2 = ((1 / 2 : Rational) ^ k) ^ 2 * (1 / 2) ^ 2 := by ring1
        _ = (1 / 4 : Rational) ^ k * (1 / 4) := congrArg₂ (· * ·) ih hHalfSq
  rw [hPow]
  ring1

/-- Doubling power identity `2^(2*k) * quarterRadius 1 k = 1`. -/
private theorem two_pow_two_mul_quarter (k : Nat) :
    (2 : Rational) ^ (2 * k) * quarterRadius 1 k = 1 := by
  rw [quarterRadius_eq_mul_pow, Rat.Fraction.Field.one_mul]
  have hFourQ : (2 : Rational) ^ 2 * (1 / 4 : Rational) = 1 := by decide +kernel
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_succ]
    calc
      (2 : Rational) ^ (2 * k) * (2 : Rational) ^ 2 * ((1 / 4 : Rational) ^ k * (1 / 4))
        = (2 : Rational) ^ (2 * k) * (1 / 4 : Rational) ^ k * ((2 : Rational) ^ 2 * (1 / 4)) := by ring1
      _ = 1 * 1 := congrArg₂ (· * ·) ih hFourQ
      _ = 1 := by decide

/-- Every positive rational `M > 0` admits a positive rational scale `s > 0` with `1 ≤ s^2 * M ≤ 2`. -/
public def rationalScaleIntoUnitTwo {M : Rational} (hM : 0 < M) :
    { s : Rational // 0 < s ∧ 1 ≤ s ^ 2 * M ∧ s ^ 2 * M ≤ 2 } := by
  let downSel := Selection.build M hM.le 0 2 (by decide)
  let sDown : Rational := (1 / 2 : Rational) ^ downSel.stage
  have hHalfPos : (0 : Rational) < 1 / 2 := by decide +kernel
  have sDownPos : 0 < sDown := Arithmetic.pow_pos_direct hHalfPos _
  have xDownPos : 0 < sDown ^ 2 * M := Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct sDownPos 2) hM
  have xDownLt : sDown ^ 2 * M < 2 := (half_pow_sq_mul M downSel.stage).symm ▸ downSel.accurate
  let upSel := Selection.build (1 : Rational) (by decide) 0 (2 * (sDown ^ 2 * M))
    (Arithmetic.mul_pos_direct (by decide) xDownPos)
  have hReach : (1 / 2 : Rational) ≤ (2 : Rational) ^ (2 * upSel.stage) * (sDown ^ 2 * M) := by
    have hAcc : quarterRadius 1 upSel.stage < 2 * (sDown ^ 2 * M) := upSel.accurate
    have hPowPos : 0 < (2 : Rational) ^ (2 * upSel.stage) :=
      Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) _
    have hMul := Arithmetic.mul_lt_mul_of_pos_left_direct hPowPos hAcc
    rw [two_pow_two_mul_quarter] at hMul
    have hHalf : (1 / 2 : Rational) < (2 : Rational) ^ (2 * upSel.stage) * (sDown ^ 2 * M) := by
      have hDiv := Arithmetic.mul_lt_mul_of_pos_left_direct hHalfPos hMul
      have hHalfTwo : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
      refine (show (1 / 2 : Rational) * 1 = 1 / 2 by decide +kernel).symm.trans_lt (hDiv.trans_eq ?_)
      calc
        (1 / 2 : Rational) * ((2 : Rational) ^ (2 * upSel.stage) * (2 * (sDown ^ 2 * M)))
          = ((1 / 2 : Rational) * 2) * ((2 : Rational) ^ (2 * upSel.stage) * (sDown ^ 2 * M)) := by ring1
        _ = 1 * ((2 : Rational) ^ (2 * upSel.stage) * (sDown ^ 2 * M)) := congrArg (· * _) hHalfTwo
        _ = (2 : Rational) ^ (2 * upSel.stage) * (sDown ^ 2 * M) := by ring1
    exact hHalf.le
  let ⟨s0, hs0, hLo, hHi⟩ := scaleUpIntoHalfTwo M hM upSel.stage sDown sDownPos xDownLt hReach
  if hGeOne : 1 ≤ s0 ^ 2 * M then
    exact ⟨s0, hs0, hGeOne, hHi.le⟩
  else
    have hLtOne : s0 ^ 2 * M < 1 := lt_of_not_ge hGeOne
    if hLe89 : s0 ^ 2 * M ≤ 8 / 9 then
      have h32Pos : (0 : Rational) < 3 / 2 := by decide +kernel
      have h32Sq : (3 / 2 : Rational) ^ 2 = 9 / 4 := by decide +kernel
      have h94Nonneg : (0 : Rational) ≤ 9 / 4 := by decide +kernel
      have hEq : ((3 / 2 : Rational) * s0) ^ 2 * M = (9 / 4 : Rational) * (s0 ^ 2 * M) := by
        calc
          ((3 / 2 : Rational) * s0) ^ 2 * M = (3 / 2 : Rational) ^ 2 * (s0 ^ 2 * M) := by ring1
          _ = (9 / 4 : Rational) * (s0 ^ 2 * M) := congrArg (· * _) h32Sq
      refine ⟨(3 / 2 : Rational) * s0, Arithmetic.mul_pos_direct h32Pos hs0, ?_, ?_⟩
      · rw [hEq]
        exact (show (1 : Rational) ≤ (9 / 4 : Rational) * (1 / 2) by decide +kernel).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hLo h94Nonneg)
      · rw [hEq]
        exact (Arithmetic.mul_le_mul_of_nonneg_left_direct hLe89 h94Nonneg).trans (by decide +kernel)
    else
      have hGt89 : (8 / 9 : Rational) < s0 ^ 2 * M := lt_of_not_ge hLe89
      have h54Pos : (0 : Rational) < 5 / 4 := by decide +kernel
      have h54Sq : (5 / 4 : Rational) ^ 2 = 25 / 16 := by decide +kernel
      have h2516Nonneg : (0 : Rational) ≤ 25 / 16 := by decide +kernel
      have hEq : ((5 / 4 : Rational) * s0) ^ 2 * M = (25 / 16 : Rational) * (s0 ^ 2 * M) := by
        calc
          ((5 / 4 : Rational) * s0) ^ 2 * M = (5 / 4 : Rational) ^ 2 * (s0 ^ 2 * M) := by ring1
          _ = (25 / 16 : Rational) * (s0 ^ 2 * M) := congrArg (· * _) h54Sq
      refine ⟨(5 / 4 : Rational) * s0, Arithmetic.mul_pos_direct h54Pos hs0, ?_, ?_⟩
      · rw [hEq]
        exact (show (1 : Rational) ≤ (25 / 16 : Rational) * (8 / 9) by decide +kernel).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hGt89.le h2516Nonneg)
      · rw [hEq]
        exact (Arithmetic.mul_le_mul_of_nonneg_left_direct hLtOne.le h2516Nonneg).trans (by decide +kernel)

/-- Build `ContactRates` with unit scale directly from a stagewise `totalMismatch` bound. -/
public def contactRates_of_totalMismatch {vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount}
    {indices : List (Fin faceCount)} {boundary : List (Topology.Polygon.Stokes.OrientedEdge vertexCount)}
    {patch : CutPatch faces indices boundary} {assembly : CutPatch.Assembly faces patch}
    (bank : ContactBank assembly)
    (family : Nat → Fin faceCount → PrimitiveValues 3)
    (paid : ∀ stage, bank.totalMismatch (family stage) ≤ quarterRadius 1 stage) :
    ContactRates bank family := by
  let make (entry : { c : SourceContact faces // c ∈ bank.entries }) : ContactRate faces family :=
    ⟨entry.val, 1, by decide, fun stage =>
      (bank.mismatch_le_totalMismatch (family stage) entry.val entry.property).trans (paid stage)⟩
  let entries := bank.entries.attach.map make
  have cover : entries.map ContactRate.contact = bank.entries :=
    (Data.List.Map.map_map ContactRate.contact make bank.entries.attach).trans
      (Data.List.attach_map_subtype_val bank.entries)
  exact ContactRates.build entries cover

/-- Build an exact `RefinementProgram` from exact `PathModel`s with geometric Cauchy increments. -/
private def ofExactSourceModels (model : Nat → PathModel) (scale : Rational)
    (nonnegative : 0 ≤ scale) (exactModel : ∀ stage, (model stage).aggregateAllowance = 0)
    (close : ∀ {earlier later}, earlier ≤ later →
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier) :
    RefinementProgram := by
  let reference := (model 0).integralSample
  let center := 2 * (scale + normSq reference)
  have centerNonnegative : 0 ≤ center :=
    Arithmetic.mul_nonneg_direct (by decide) (add_nonneg nonnegative (normSq_nonneg _))
  refine ⟨model, scale, nonnegative, ?_, ?_, center, centerNonnegative, ?_⟩
  · intro stage
    exact (exactModel stage).trans_le (quarterRadius_nonneg nonnegative stage)
  · intro earlier later order
    exact (normSq_eq_canonical _).symm.trans_le (close order)
  · intro stage
    let reading := (model stage).integralSample
    have displacement := (close (Nat.zero_le stage)).trans (quarterRadius_le_scale nonnegative 0)
    have sum := normSq_sub_le_via reading reference 0
    have original := congrArg normSq (Gaussian.Basic.sub_zero reading)
    have anchor := congrArg (fun point => 2 * (normSq (reading - reference) + normSq point))
      (Gaussian.Basic.sub_zero reference)
    have bounded := (original.symm.trans_le (sum.trans_eq anchor)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct displacement
        (Basic.le_refl (normSq reference))) (by decide : (0 : Rational) ≤ 2))
    exact (normSq_eq_canonical _).symm.trans_le bounded

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth}
  {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

set_option cleanup.letToHave false in
/-- Source-edge refinement models for ordinary `LeafPrimitives` (opaque body behind `prepareOrdinaryChartSources`). -/
public def prepareOrdinaryChartSources_models
    (tol : Nat → Rational) (tolLe : ∀ stage, tol stage ≤ quarterRadius 1 stage)
    (paid : (stage : Nat) → LeafRefinements models (tol stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (source : SourceEdge assembly.count) :
    { program : RefinementProgram //
      ∀ stage, (program.model stage).aggregateAllowance = 0 ∧
        (program.model stage).integralSample =
          source.increment ((primitives stage).cornerValues assembly) } := by
  let position := Coordinates.sourcePosition refined coordinates assembly source
  let retained := (((models.get position.1).get position.2.1).get position.2.2.1).2.val
  let bounds := rows.preparePrimitivePayment retained.aligned.domain.2.val retained.region.bound
    retained.region.positive
  let projected := source.project assembly.triangulation.faces
  let width := normSq (vertices.coordinate projected.finish - vertices.coordinate projected.start)
  let gain := bounds.2.2.val
  let scale := 8 * gain * width
  let model := fun stage => (primitives stage).sourcePathModel assembly source
  have widthNonnegative : 0 ≤ width := normSq_nonneg _
  have gainNonnegative : 0 ≤ gain := bounds.2.2.property.2
  have scaleNonnegative : 0 ≤ scale :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) gainNonnegative) widthNonnegative
  have close {earlier later : Nat} (order : earlier ≤ later) :
      normSq ((model later).integralSample - (model earlier).integralSample) ≤ quarterRadius scale earlier := by
    have exactSamples := congrArg₂ (fun last first : Canonical => normSq (last - first))
      ((primitives later).sourcePathModel_integral assembly source)
      ((primitives earlier).sourcePathModel_integral assembly source)
    have paidGap := LeafPrimitives.source_increment_restaged_le
      (earlierPaid := paid earlier) (laterPaid := paid later)
      (primitives earlier) (primitives later) assembly ordered source bounds
    have antitone := (tolLe later).trans (quarterRadius_antitone (show (0 : Rational) ≤ 1 from by decide) order)
    have fixed := tolLe earlier
    have affine : 4 * gain * (quarterRadius 1 earlier + quarterRadius 1 earlier) * width =
        quarterRadius scale earlier := by
      rw [quarterRadius_eq_mul_pow 1 earlier, quarterRadius_eq_mul_pow scale earlier]
      dsimp only [scale]
      ring1
    exact exactSamples.trans_le (paidGap.trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct fixed antitone)
          (Arithmetic.mul_nonneg_direct (by decide) gainNonnegative)) widthNonnegative).trans_eq affine))
  refine ⟨ofExactSourceModels model scale scaleNonnegative
    (fun stage => (primitives stage).sourcePathModel_allowance assembly source) close, fun stage => ?_⟩
  exact ⟨(primitives stage).sourcePathModel_allowance assembly source,
    (primitives stage).sourcePathModel_integral assembly source⟩

set_option cleanup.letToHave false in
/-- Build a coherent `ChartSourceFamily` for ordinary `LeafPrimitives` at any schedule bounded by `quarterRadius 1`. -/
@[expose] public def prepareOrdinaryChartSources
    (tol : Nat → Rational) (tolLe : ∀ stage, tol stage ≤ quarterRadius 1 stage)
    (paid : (stage : Nat) → LeafRefinements models (tol stage))
    (primitives : (stage : Nat) → LeafPrimitives rows models (paid stage).stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) :
    ChartSourceFamily assembly.count :=
  ⟨fun stage => (primitives stage).cornerValues assembly,
    prepareOrdinaryChartSources_models tol tolLe paid primitives assembly ordered⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
