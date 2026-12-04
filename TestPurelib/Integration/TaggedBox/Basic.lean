module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Request
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Geometry.Rational.Box.Polynomial.Zero
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Actual signed readings on a two-cell rectangular cut -/

namespace TestPurelib.Integration.TaggedBox.Basic

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Rational

private theorem inside : Box.unit.xLower ≤ (1 / 2 : Rational) ∧ (1 / 2 : Rational) ≤ Box.unit.xUpper := by decide

private def leftTag : Tagged (Box.unit.verticalLeft (1 / 2) inside) :=
  ⟨⟨0, 0⟩, by decide⟩

private def rightTag : Tagged (Box.unit.verticalRight (1 / 2) inside) :=
  ⟨⟨1, 1⟩, by decide⟩

private def mesh : Mesh Box.unit := .vertical (1 / 2) inside (.leaf leftTag) (.leaf rightTag)

private def source (_point : Canonical) : Rational := -3

private def model : Sparse Rational 2 := Sparse.constant (-2)

private def variationModel : Sparse Rational 2 := Sparse.constant (-3)

private theorem sourceResidual (point : Canonical) (_inside : Box.unit.Contains point) :
    (source point - model.eval (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ 1 := by
  rw [model, Sparse.eval_constant]
  change ((-3 : Rational) - -2) ^ 2 ≤ 1
  decide

private theorem modelResidual (point : Canonical) (_inside : Box.unit.Contains point) :
    (source point - variationModel.eval (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ 0 := by
  rw [variationModel, Sparse.eval_constant]
  change ((-3 : Rational) - -3) ^ 2 ≤ 0
  decide

private theorem fine : mesh.Fine 2 := by
  change (Box.unit.verticalLeft (1 / 2) inside).diagonalSq ≤ 2 ∧
    (Box.unit.verticalRight (1 / 2) inside).diagonalSq ≤ 2
  constructor <;> decide

/-- The two original tags give a negative exact weighted source sum. -/
theorem actual_reading : mesh.reading source = -3 := by decide

/-- The same negative samples obey the signed boundary-cover payment. -/
theorem boundary_signed_payment :
    -(([Box.unit].map fun candidate => Box.Content.boxContent
        (candidate.enlarge 2 (by decide))).sum * 3) ≤
      (((mesh.observe source).boundarySamples [Box.unit]).map Mesh.Sample.weighted).sum ∧
    (((mesh.observe source).boundarySamples [Box.unit]).map Mesh.Sample.weighted).sum ≤
      ([Box.unit].map fun candidate => Box.Content.boxContent (candidate.enlarge 2 (by decide))).sum * 3 := by
  apply (mesh.observe source).boundarySamples_weighted_cover_bounds [Box.unit] (by decide) (by decide)
    (Mesh.Fine.mono mesh fine (by decide))
  intro sample _
  rw [sample.value_eq]
  change -(3 : Rational) ≤ -3 ∧ (-3 : Rational) ≤ 3
  exact ⟨by decide, by decide⟩


/-- The polynomial moment differs from that actual sum and obeys the derived finite bound. -/
theorem comparison :
    Sparse.rectangleIntegral Box.unit model = -2 ∧
      -(3 : Rational) ≤ Sparse.rectangleIntegral Box.unit model - mesh.reading source ∧
      Sparse.rectangleIntegral Box.unit model - mesh.reading source ≤ 3 := by
  have paid : mesh.Paid source model 1 0 := by
    constructor <;> constructor
    · intro point inside
      exact sourceResidual point ((Box.unit.verticalLeft_refines _ _).contains inside)
    · intro point _inside
      change ((-3 : Rational) - -3) ^ 2 ≤ 0
      decide
    · intro point inside
      exact sourceResidual point ((Box.unit.verticalRight_refines _ _).contains inside)
    · intro point _inside
      change ((-3 : Rational) - -3) ^ 2 ≤ 0
      decide
  have bounds := mesh.moment_error_bounds source model 1 0 3 (by decide) (by decide) paid
  constructor
  · decide
  · change -(3 : Rational) ≤ Sparse.rectangleIntegral Box.unit model - mesh.reading source ∧
        Sparse.rectangleIntegral Box.unit model - mesh.reading source ≤ 3 at bounds
    exact bounds

/-- The same cut tree constructs variation evidence from the actual geometric diagonal bound. -/
theorem geometric_comparison (radius : Rational) (nonnegative : 0 ≤ radius)
    (payment : 8 * (1 + 3 * (0 + (Sparse.Bounds.bounds variationModel Box.unit.coordinateSqBound).slope * 2 + 0)) ≤
      radius ^ 2) :
    -(radius * Content.boxContent Box.unit) ≤
        Sparse.rectangleIntegral Box.unit model - mesh.reading source ∧
      Sparse.rectangleIntegral Box.unit model - mesh.reading source ≤
        radius * Content.boxContent Box.unit := by
  have paid := mesh.paid_of_fine (Purelib.Geometry.Rational.Box.refines_refl _) source model
    variationModel 1 0 2 (by decide) sourceResidual modelResidual fine
  exact mesh.moment_error_bounds source model 1 _ radius nonnegative payment paid

/-- The computed four-quadrant midpoint mesh reads the same negative source on its actual anchors. -/
theorem uniform_reading : (Mesh.uniform Box.unit 1).reading source = -3 := by decide

/-- The constructed mesh has the original unit box's proved quarter-power size. -/
theorem uniform_size : (Mesh.uniform Box.unit 1).Fine
    (quarterRadius Box.unit.diagonalSq 1) :=
  Mesh.uniform_fine Box.unit 1

/-- A positive diagonal request selects an actual finite mesh with the requested bound. -/
theorem selected_size : (Mesh.forTolerance Box.unit (1 / 2)).Fine (1 / 2) :=
  Mesh.forTolerance_fine Box.unit (1 / 2) (by decide)

private def zeroBoundary :=
  PolynomialBoundary.ofPolynomials Box.unit
    PolynomialBoundary.Zero.polynomial
    PolynomialBoundary.Zero.polynomial

private def zeroFamily := PolynomialBoundary.Zero.family zeroBoundary

private def zeroProgram := PolynomialBoundary.Family.program
  zeroFamily 0 (by decide) (PolynomialBoundary.Zero.coherent zeroFamily)

private theorem zeroIntegrates :
    Family.Integrates
      zeroFamily (fun _ => 0) 0 zeroProgram :=
  PolynomialBoundary.Zero.integrates zeroFamily (fun _ => 0)
    (fun _ => rfl) zeroProgram rfl

/-- The original constructed cached program satisfies a fixed positive tagged-mesh request. -/
theorem requested_program_comparison :
    let depth := Family.Integrates.requestDepth 0 10
    let model := Sparse.sub
      (Sparse.derivative 0 (PolynomialBoundary.Zero.polynomial))
      (Sparse.derivative 1 (PolynomialBoundary.Zero.polynomial))
    Norm.Basic.normSq (zeroProgram.approximation.sample depth -
      (⟨(Family.Integrates.requestMesh Box.unit model 10).reading
        (fun _ => 0), 0⟩ : Canonical)) ≤
      (10 * Content.boxContent Box.unit) ^ 2 :=
  zeroIntegrates.request_sample_error_sq_le 10 (by decide)

/-- A deeper uniform mesh pays the original request against every later program sample. -/
theorem deeper_uniform_requested_program_comparison (later : Nat)
    (ordered : Family.Integrates.requestDepth 0 10 ≤ later) :
    let model := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
    let tolerance := Family.Integrates.requestTolerance Box.unit model 10
    let meshDepth := Geometric.Search.firstQuarterBelow Box.unit.diagonalSq 0 tolerance + 1
    let supplied := Mesh.uniform Box.unit meshDepth
    Norm.Basic.normSq (zeroProgram.approximation.sample later -
      (⟨supplied.reading (fun _ => 0), 0⟩ : Canonical)) ≤
      (10 * Content.boxContent Box.unit) ^ 2 := by
  let model := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
    (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
  let tolerance := Family.Integrates.requestTolerance Box.unit model 10
  have budgetPositive : 0 < Family.Integrates.requestBudget 10 := by
    change 0 < (10 : Rational) ^ 2 / 80
    decide +kernel
  have slopeNonnegative : 0 ≤ (Sparse.Bounds.bounds model Box.unit.coordinateSqBound).slope :=
    (Sparse.Bounds.nonnegative model _ Box.unit.coordinateSqBound_nonneg).2
  have positive : 0 < tolerance := Budget.Weighted.allowance_positive budgetPositive slopeNonnegative
  let meshDepth := Geometric.Search.firstQuarterBelow Box.unit.diagonalSq 0 tolerance
  have small := Geometric.Search.firstQuarterBelow_accurate
    Box.unit.diagonalSq Box.unit.diagonalSq_nonneg 0 tolerance positive
  have laterSmall := quarterRadius_antitone Box.unit.diagonalSq_nonneg
    (Nat.le_succ meshDepth)
  have fine := Mesh.Fine.mono (Mesh.uniform Box.unit (meshDepth + 1))
    (Mesh.uniform_fine Box.unit (meshDepth + 1)) (laterSmall.trans small.le)
  have radiusPositive : 0 < (10 : Rational) := by decide
  have result := zeroIntegrates.request_fine_later_sample_error_sq_le 10 radiusPositive later ordered
    (Mesh.uniform Box.unit (meshDepth + 1)) fine
  exact result

private def observation := mesh.observe source

private def cutPoint : Box := Box.Point.pointBox ⟨1 / 2, 0⟩

private def leftPoint : Box := Box.Point.pointBox ⟨0, 0⟩

private def narrowBoundary : Box where
  xLower := 2 / 5
  xUpper := 3 / 5
  yLower := 0
  yUpper := 1 / 4
  x_valid := by decide
  y_valid := by decide

/-- Closed overlap retains both original leaves when a point lies on their shared cut. -/
theorem boundary_cut_samples :
    ((observation.boundarySamples [cutPoint]).map Mesh.Sample.weight) = [1 / 2, 1 / 2] := by decide

/-- Overlapping point covers do not duplicate a leaf's original sample. -/
theorem boundary_overlapping_samples :
    ((observation.boundarySamples [leftPoint, cutPoint, cutPoint]).map Mesh.Sample.weighted) =
      [-3 / 2, -3 / 2] := by decide

/-- A point on the cut selects both original leaves and their weights fit its enlarged content. -/
theorem boundary_cut_payment :
    ((observation.boundarySamples [cutPoint]).map Mesh.Sample.weight).sum = 1 ∧
      (1 : Rational) ≤ 16 := by
  have fineTwo : mesh.Fine ((2 : Rational) ^ 2) := by
    change (Box.unit.verticalLeft (1 / 2) inside).diagonalSq ≤ (2 : Rational) ^ 2 ∧
      (Box.unit.verticalRight (1 / 2) inside).diagonalSq ≤ (2 : Rational) ^ 2
    constructor <;> decide
  have paid := observation.boundarySamples_cover_le [cutPoint] (margin := 2) (by decide) fineTwo
  have weights : ((observation.boundarySamples [cutPoint]).map Mesh.Sample.weight).sum = 1 := by decide
  have budget : ([cutPoint].map fun candidate => Content.boxContent (candidate.enlarge 2 (by decide))).sum =
      (16 : Rational) := by decide
  rw [weights, budget] at paid
  exact ⟨weights, paid⟩

/-- Overlapping point and narrow covers retain each leaf once and pay its original weight. -/
theorem boundary_narrow_cover_payment :
    ((observation.boundarySamples [cutPoint, narrowBoundary]).map Mesh.Sample.weight).sum = 1 ∧
      (1 : Rational) ≤ ([cutPoint, narrowBoundary].map fun candidate =>
        Content.boxContent (candidate.enlarge 2 (by decide))).sum := by
  have fineTwo : mesh.Fine ((2 : Rational) ^ 2) := by
    change (Box.unit.verticalLeft (1 / 2) inside).diagonalSq ≤ (2 : Rational) ^ 2 ∧
      (Box.unit.verticalRight (1 / 2) inside).diagonalSq ≤ (2 : Rational) ^ 2
    constructor <;> decide
  have paid := observation.boundarySamples_cover_le [cutPoint, narrowBoundary] (margin := 2) (by decide) fineTwo
  have weights : ((observation.boundarySamples [cutPoint, narrowBoundary]).map Mesh.Sample.weight).sum = 1 := by decide
  rw [weights] at paid
  exact ⟨weights, paid⟩

/-- A positive request constructs its own fine mesh from the actual point and narrow cover. -/
theorem boundary_allocated_mesh_payment :
    let cover := [cutPoint, narrowBoundary]
    let selected := Mesh.coverMesh Box.unit cover 1
    (((selected.observe source).boundarySamples cover).map Mesh.Sample.weight).sum ≤
      (cover.map Content.boxContent).sum + 1 :=
  Mesh.coverMesh_observation_le Box.unit [cutPoint, narrowBoundary] (by decide) source

/-- The retained ordered cache contains both original boxes' signed source contributions. -/
theorem observed_entries : (observation.samples.map Mesh.Sample.weighted) = [-3 / 2, -3 / 2] := by decide

/-- The cached total uses the same exact source readings and weights. -/
theorem observed_total : observation.total = -3 := by decide

/-- The fixed request compares the original program to the selected mesh's retained observation. -/
theorem requested_observation_comparison :
    let depth := Family.Integrates.requestDepth 0 10
    let model := Sparse.sub
      (Sparse.derivative 0 (PolynomialBoundary.Zero.polynomial))
      (Sparse.derivative 1 (PolynomialBoundary.Zero.polynomial))
    let selected := Family.Integrates.requestMesh Box.unit model 10
    let cached := selected.observe (fun _ => 0)
    Norm.Basic.normSq (zeroProgram.approximation.sample depth -
      (⟨cached.total, 0⟩ : Canonical)) ≤
      (10 * Content.boxContent Box.unit) ^ 2 :=
  zeroIntegrates.request_observation_error_sq_le 10 (by decide) _

/-- The separate tolerance requests construct distinct four-leaf and sixteen-leaf meshes. -/
theorem separately_selected_mesh_sizes :
    ((Mesh.forTolerance Box.unit 2).observe (fun _ => 0)).samples.length = 4 ∧
      ((Mesh.forTolerance Box.unit (1 / 2)).observe (fun _ => 0)).samples.length = 16 := by
  decide

/-- A nonnegative rational is paid by the square of its successor. -/
private theorem successor_square_payment (value : Rational) (nonnegative : 0 ≤ value) :
    value ≤ (value + 1) ^ 2 := by
  have tail := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct value) nonnegative)
    (by decide : (0 : Rational) ≤ 1)
  have shifted := Arithmetic.add_le_add_right_direct tail value
  calc
    value = (0 + 0 + 0) + value := by ring1
    _ ≤ (value ^ 2 + value + 1) + value := shifted
    _ = (value + 1) ^ 2 := by ring1

/-- Two separately selected fine meshes retain and compare their own zero-scale observations. -/
theorem separately_selected_zero_observations
    (state : zeroProgram.output.name.process.State) :
    let slope := (Sparse.Bounds.bounds
      (Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
        (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)) Box.unit.coordinateSqBound).slope
    let firstRadius := 8 * (3 * (slope * 2)) + 1
    let secondRadius := (8 * (3 * (slope * (1 / 2))) + 1) + 1
    let first := (Mesh.forTolerance Box.unit 2).observe (fun _ => 0)
    let second := (Mesh.forTolerance Box.unit (1 / 2)).observe (fun _ => 0)
    let prepared := zeroProgram.prepare ⟨0, 1, by decide⟩
    let ball := zeroProgram.output.name.process.ball state
    Norm.Basic.normSq ((⟨first.total, 0⟩ : Canonical) - (⟨second.total, 0⟩ : Canonical)) ≤
        2 * ((firstRadius * Box.Content.boxContent Box.unit) ^ 2 +
          (secondRadius * Box.Content.boxContent Box.unit) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨first.total, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (firstRadius * Box.Content.boxContent Box.unit) ^ 2) ∧
      Norm.Basic.normSq (ball.center - (⟨second.total, 0⟩ : Canonical)) ≤
        2 * (4 * (prepared.radiusSq + ball.radiusSq) +
          (secondRadius * Box.Content.boxContent Box.unit) ^ 2) := by
  let slope := (Sparse.Bounds.bounds
    (Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)) Box.unit.coordinateSqBound).slope
  let firstAmount : Rational := 8 * (3 * (slope * 2))
  let secondAmount : Rational := 8 * (3 * (slope * (1 / 2))) + 1
  have slopeNonnegative : 0 ≤ slope := (Sparse.Bounds.nonnegative _ _ Box.unit.coordinateSqBound_nonneg).2
  have firstAmountNonnegative : 0 ≤ firstAmount :=
    Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3)
        (Arithmetic.mul_nonneg_direct slopeNonnegative (by decide)))
  have secondAmountNonnegative : 0 ≤ secondAmount := by
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3)
          (Arithmetic.mul_nonneg_direct slopeNonnegative (by decide : (0 : Rational) ≤ 1 / 2))))
      (by decide : (0 : Rational) ≤ 1)
    change 0 + 0 ≤ secondAmount at h
    exact h
  have firstRadiusNonnegative : 0 ≤ firstAmount + 1 := by
    have h := Arithmetic.add_le_add_direct firstAmountNonnegative (by decide : (0 : Rational) ≤ 1)
    change 0 + 0 ≤ firstAmount + 1 at h
    exact h
  have secondRadiusNonnegative : 0 ≤ secondAmount + 1 := by
    have h := Arithmetic.add_le_add_direct secondAmountNonnegative (by decide : (0 : Rational) ≤ 1)
    change 0 + 0 ≤ secondAmount + 1 at h
    exact h
  have residualZero (depth : Nat) : quarterRadius 0 depth = 0 := by
    rw [quarterRadius_eq_mul_pow, Fraction.Field.zero_mul_direct]
  have firstPayment : 8 * (quarterRadius 0
        (zeroProgram.prepare ⟨0, 1, by decide⟩).index +
      3 * (quarterRadius 0 0 + slope * 2 +
        quarterRadius 0 0)) ≤ (firstAmount + 1) ^ 2 := by
    simp only [residualZero]
    have same : 8 * (0 + 3 * (0 + slope * 2 + 0)) = firstAmount := by dsimp [firstAmount]; ring1
    rw [same]
    exact successor_square_payment firstAmount firstAmountNonnegative
  have secondPayment : 8 * (quarterRadius 0
        (zeroProgram.prepare ⟨0, 1, by decide⟩).index +
      3 * (quarterRadius 0 0 + slope * (1 / 2) +
        quarterRadius 0 0)) ≤ (secondAmount + 1) ^ 2 := by
    simp only [residualZero]
    have same : 8 * (0 + 3 * (0 + slope * (1 / 2) + 0)) =
        8 * (3 * (slope * (1 / 2))) := by ring1
    rw [same]
    have extra := Arithmetic.add_le_add_direct (le_refl (8 * (3 * (slope * (1 / 2)))))
      (by decide : (0 : Rational) ≤ 1)
    have addOne : 8 * (3 * (slope * (1 / 2))) ≤ secondAmount := by
      change 8 * (3 * (slope * (1 / 2))) + 0 ≤ secondAmount at extra
      have identity : 8 * (3 * (slope * (1 / 2))) + 0 = 8 * (3 * (slope * (1 / 2))) := by ring1
      rw [identity] at extra
      exact extra
    exact addOne.trans (successor_square_payment secondAmount secondAmountNonnegative)
  have comparison := zeroIntegrates.selected_readings_output_error_sq_le 0 1 (by decide) state
    0 0 2 (1 / 2) (firstAmount + 1) (secondAmount + 1)
    (by decide) (by decide) firstRadiusNonnegative secondRadiusNonnegative firstPayment secondPayment
  simpa only [Mesh.Observation.total_reading] using comparison

private theorem positiveScaleCoherent : PolynomialBoundary.Family.Coherent zeroFamily 1 := by
  intro earlier later _
  rw [PolynomialBoundary.Zero.moment, PolynomialBoundary.Zero.moment,
    Purelib.Data.Gaussian.Basic.sub_self, Norm.Basic.normSq_zero]
  exact quarterRadius_nonneg (by decide) earlier

private def positiveScaleProgram := PolynomialBoundary.Family.program
  zeroFamily 1 (by decide) positiveScaleCoherent

private theorem zeroSourcePositiveScale :
    Family.Integrates zeroFamily (fun _ => 0) 0 positiveScaleProgram :=
  Family.Integrates.ofProgram zeroFamily _ 0 (by decide) 1 (by decide)
    positiveScaleCoherent (by decide) positiveScaleProgram rfl
    (PolynomialBoundary.Zero.residual (fun _ => 0) (fun _ => rfl))

/-- A zero source residual still selects a program stage using the separate positive error scale. -/
theorem zero_residual_positive_program_scale
    (state : positiveScaleProgram.output.name.process.State) :
    let model := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
    let observed := (Family.Integrates.requestMesh Box.unit model 10).observe (fun _ => 0)
    let refined := positiveScaleProgram.output.name.process.refine state 1 (by decide)
    let ball := positiveScaleProgram.output.name.process.ball refined
    ball.radiusSq < 1 ∧
      Norm.Basic.normSq (ball.center - (⟨observed.total, 0⟩ : Canonical)) ≤
        2 * (4 * (1 + 1) + (10 * Content.boxContent Box.unit) ^ 2) :=
  zeroSourcePositiveScale.request_refined_output_center_error_sq_le 10 1 (by decide) (by decide) state

/-- Two separate requests retain their actual observations even with zero source residual scale. -/
theorem two_requests_zero_residual
    (state : positiveScaleProgram.output.name.process.State) :
    let firstDepth := Family.Integrates.requestDepth 0 10
    let secondDepth := Family.Integrates.requestDepth 0 20
    let firstModel := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
    let secondModel := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
    let first := (Family.Integrates.requestMesh Box.unit firstModel 10).observe (fun _ => 0)
    let second := (Family.Integrates.requestMesh Box.unit secondModel 20).observe (fun _ => 0)
    let prepared := positiveScaleProgram.prepare ⟨max firstDepth secondDepth, 1, by decide⟩
    let ball := positiveScaleProgram.output.name.process.ball state
    Norm.Basic.normSq ((⟨first.total, 0⟩ : Canonical) - (⟨second.total, 0⟩ : Canonical)) ≤
      2 * ((10 * Content.boxContent Box.unit) ^ 2 + (20 * Content.boxContent Box.unit) ^ 2) ∧
    Norm.Basic.normSq (ball.center - (⟨first.total, 0⟩ : Canonical)) ≤
      2 * (4 * (prepared.radiusSq + ball.radiusSq) + (10 * Content.boxContent Box.unit) ^ 2) ∧
    Norm.Basic.normSq (ball.center - (⟨second.total, 0⟩ : Canonical)) ≤
      2 * (4 * (prepared.radiusSq + ball.radiusSq) + (20 * Content.boxContent Box.unit) ^ 2) :=
  zeroSourcePositiveScale.request_observations_output_error_sq_le 10 20 1 (by decide) (by decide) (by decide) state

/-- One positive request pays both the actual tagged observation and the separately refined output. -/
theorem single_request_zero_residual_positive_program_scale
    (target : Rational) (positive : 0 < target)
    (state : positiveScaleProgram.output.name.process.State) :
    let radius := Family.Integrates.outputRequestRadius Box.unit target
    let outputTarget := Family.Integrates.outputRequestTarget target
    let model := Sparse.sub (Sparse.derivative 0 PolynomialBoundary.Zero.polynomial)
      (Sparse.derivative 1 PolynomialBoundary.Zero.polynomial)
    let observed := (Family.Integrates.requestMesh Box.unit model radius).observe (fun _ => 0)
    let refined := positiveScaleProgram.output.name.process.refine state outputTarget
      (Family.Integrates.outputRequestTarget_positive positive)
    let ball := positiveScaleProgram.output.name.process.ball refined
    0 < radius ∧ 0 < outputTarget ∧ ball.radiusSq < outputTarget ∧
      Norm.Basic.normSq (ball.center - (⟨observed.total, 0⟩ : Canonical)) < target := by
  exact ⟨Family.Integrates.outputRequestRadius_positive Box.unit positive,
    Family.Integrates.outputRequestTarget_positive positive,
    zeroSourcePositiveScale.output_request target positive state⟩


end TestPurelib.Integration.TaggedBox.Basic
