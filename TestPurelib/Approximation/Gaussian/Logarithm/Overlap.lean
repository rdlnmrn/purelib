module

import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Refinement.Inspection
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Reference
import Purelib.Data.Rat.Fraction.Literal

/-!
# Small overlap of actual anchored source programs

Two original charts at the same nontrivial circle point retain distinct
apartness guards. Actual source-candidate bounds place both original
outputs in one small cell, so their transition is derived to be zero. The
original source integration cell has an independently read nonzero value.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Overlap

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Name.Coherent.Refinement (Inspection State)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart
open Purelib.RationalFunctions
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn

/-- Retain the original positive rational circle parameter. -/
private def time : Rational := rationalLiteral 1 24 (by decide)

/-- The supplied original circle endpoint has the same small nonzero rational parameter. -/
private def point : Canonical := (Circle.circle 1).point time

/-- Read the actual original circle coordinates without replacing its owner. -/
private theorem point_eq : point = (⟨rationalLiteral 575 577 (by decide),
    rationalLiteral 48 577 (by decide)⟩ : Canonical) := by
  change (Circle.circle 1).point time = _
  apply Data.Gaussian.Field.mul_right_cancel_of_ne (Circle.circle_denominator_ne 1 time)
  rw [← Curve.RationalCurve.numeratorAt_eq_point_mul_denominatorAt _ _ (Circle.circle_denominator_ne 1 time),
    Circle.circle_numeratorAt, Circle.circle_denominatorAt, Data.Gaussian.Basic.one_mul]
  apply Data.Gaussian.Basic.ext <;> decide

/-- Retain the exact squared bound for the original reduced circle input. -/
private def reducedRadius : Rational := rationalLiteral 1 576 (by decide)

/-- Retain the exact finite source-sample quadrance bound. -/
private def sampleRadius : Rational := rationalLiteral 1 64 (by decide)

/-- Construct each original chart from its own supplied positive denominator guard. -/
private def chart (lower : Rational) (positive : 0 < lower) (admitted : lower ≤ 2) :
    Logarithm.Chart (Named.exact point) :=
  Logarithm.Chart.ofBounds (Named.exact point) 1 lower positive
    (by
      intro state candidate possible
      change candidate = point at possible
      rw [possible]
      exact admitted.trans (by rw [point_eq]; decide))
    (by
      intro numerator denominator numeratorPossible denominatorPossible
      change numerator = point at numeratorPossible
      change denominator = point at denominatorPossible
      rw [numeratorPossible, denominatorPossible, point_eq]
      decide)
    (Named.exact 0)

/-- Retain the first original source chart and its lower-one guard. -/
private def firstChart := chart 1 (by decide) (by decide)

/-- Retain the second original source chart and its independently chosen lower-two guard. -/
private def secondChart := chart 2 (by decide) (by decide)

/-- Adopt the exact first chart cache in its original anchored parent. -/
private def first := Anchor.Unit.ofChart (CoherentNamed.Coherence.exact point) firstChart rfl rfl

/-- Adopt the exact second chart cache in its original anchored parent. -/
private def second := Anchor.Unit.ofChart (CoherentNamed.Coherence.exact point) secondChart rfl rfl

/-- The original anchored parents retain both supplied chart caches literally. -/
theorem original_chart_caches : first.chart = firstChart ∧ second.chart = secondChart := ⟨rfl, rfl⟩

/-- The original first chart's actual reduced coordinate is its same circle parameter. -/
private theorem first_reduced : Exact.Reconstruction.exactReducedValue point firstChart =
    (⟨0, time⟩ : Canonical) := Circle.exactReducedValue time firstChart rfl

/-- Both original denominator guards remain their independently supplied values. -/
theorem original_guards :
    first.chart.denominatorApart.lowerSq = 1 ∧ second.chart.denominatorApart.lowerSq = 2 := ⟨rfl, rfl⟩

/-- The retained cell contains the original small source increments. -/
private def cell : Cell := ⟨0, 1 / 16, by decide, by decide⟩

/-- Every actual reduced candidate is bounded by the same original exact circle coordinate. -/
private theorem reduced_bound (original : Anchored.AnchoredChart (CoherentNamed.Coherence.exact point))
    (factor : original.chart.factor = 1) {candidate : Canonical}
    (possible : (Reduction.reduced (Named.exact point) original.chart.factor
      original.chart.denominatorApart).process.Possible
      (Reduction.reduced (Named.exact point) original.chart.factor original.chart.denominatorApart).state candidate) :
    normSq candidate ≤ reducedRadius := by
  rcases Reduction.reduced_possible (Named.exact point) original.chart.factor
    original.chart.denominatorApart possible with
      ⟨numerator, denominator, numeratorPossible, denominatorPossible, valueEq⟩
  change numerator = point at numeratorPossible
  change denominator = point at denominatorPossible
  rw [valueEq, numeratorPossible, denominatorPossible, factor, point_eq]
  decide

/-- The actual source samples and retained correction admit the original anchored output in the small cell. -/
private theorem member (original : Anchored.AnchoredChart (CoherentNamed.Coherence.exact point))
    (factor : original.chart.factor = 1) (correction : original.chart.correction = Named.exact 0) :
    Cell.CellMember cell original.output :=
  original.output_member cell reducedRadius 0 (reduced_bound original factor)
    (by
      intro candidate possible
      rw [correction] at possible
      change candidate = 0 at possible
      rw [possible]
      decide)
    (by decide)

/-- Both actual retained source programs satisfy the proved whole-process membership conditions. -/
theorem original_memberships : Cell.CellMember cell first.output ∧ Cell.CellMember cell second.output :=
  ⟨member first rfl rfl, member second rfl rfl⟩

/-- The original chart transition is derived to be zero from its genuine source-cell bounds and inverse laws. -/
def original_transition_zero : Equivalence.NamedEquivalent (Transition.transition first second).name (Named.exact 0) :=
  Transition.zero_ofCell first second cell (by decide) original_memberships.1 original_memberships.2

/-- Retain the actual original source program view indexed by the first supplied chart cache. -/
private def source := Primitive.source point firstChart

/-- Every original finite source sample inherits the sharper actual reduced-input bound. -/
theorem original_source_samples (depth : Nat) :
    normSq (source.sample depth) ≤ sampleRadius := by
  have estimate := Local.Horner.Sample.sample_normSq_le_nine
    (Exact.Reconstruction.exactReducedValue_disk point firstChart) depth
  change normSq (Local.Horner.Sample.sample
    (Exact.Reconstruction.exactReducedValue point firstChart) depth) ≤ sampleRadius
  apply estimate.trans
  rw [first_reduced]
  decide

/-- The same original source-program cache admits every possible later sample in the retained small cell. -/
theorem original_source_membership : Cell.CellMember cell (Riemann.Periods.PeriodMatrix.geometricNamed source) := by
  constructor
  intro candidate possible
  rcases possible with ⟨index, _, valueEq⟩
  rw [valueEq]
  change normSq (source.sample index - 0) ≤ 1 / 16
  rw [Data.Gaussian.Basic.sub_zero]
  exact (original_source_samples index).trans (by decide)

/-- Retain the actual source coordinate cache for a nonzero original integration cell. -/
private def coordinate := Spatial.Coordinate.build 0 (Exact.Reconstruction.exactReducedValue point firstChart)

/-- Retain one original source polynomial, its genuine derivative and the same original spatial cell. -/
private def stage := Local.Primitive.Stage.build coordinate 0

/-- The original finite integration cell independently reads the nonzero first Horner increment. -/
theorem original_cell_readback : stage.pullback.model.integralSample = (⟨0, 1 / 12⟩ : Canonical) := by
  rw [stage.integralSample, first_reduced]
  change (⟨0, 1 / 12⟩ : Canonical) - 0 = ⟨0, 1 / 12⟩
  exact Data.Gaussian.Basic.sub_zero _

/-- Retain the original exact-unit source anchor shared by both actual primitive paths. -/
private def seed := Anchor.Unit.exactOneAnchor

/-- Cache the original seed endpoint outside the source-stage producers. -/
private def seedReduced := Exact.Reconstruction.exactReducedValue 1 seed.chart

/-- Retain the actual first chart endpoint once for all source depths. -/
private def firstReduced := Exact.Reconstruction.exactReducedValue point first.chart

/-- Retain the actual second chart endpoint once with its distinct original guard. -/
private def secondReduced := Exact.Reconstruction.exactReducedValue point second.chart

/-- Retain the actual first coordinate independently of its stage producer. -/
private def firstCoordinate := Spatial.Coordinate.build seedReduced firstReduced

/-- Retain the actual second coordinate independently of its stage producer. -/
private def secondCoordinate := Spatial.Coordinate.build seedReduced secondReduced

/-- Materialize first source stages from the same retained coordinate and endpoint caches. -/
private def firstStages (depth : Nat) :=
  Local.Primitive.Stage.build (start := seedReduced) (finish := firstReduced) firstCoordinate depth

/-- Materialize second source stages without rebuilding either original reduced endpoint. -/
private def secondStages (depth : Nat) :=
  Local.Primitive.Stage.build (start := seedReduced) (finish := secondReduced) secondCoordinate depth

/-- Retain the first original anchored-source edge, including its actual program and both original charts. -/
private def firstEdge := Primitive.edge 1 point seed first firstCoordinate firstStages
  (Equivalence.NamedEquivalent.refl _)

/-- Retain the second original anchored-source edge with its distinct original target guard. -/
private def secondEdge := Primitive.edge 1 point seed second secondCoordinate secondStages
  (Equivalence.NamedEquivalent.refl _)

/-- The first original source path stores its supplied edge and terminating original output. -/
private def firstPath := Integration.Path.Primitive.PrimitivePath.cons firstEdge (.nil first.output)

/-- The second original source path stores its independently retained source edge and output. -/
private def secondPath := Integration.Path.Primitive.PrimitivePath.cons secondEdge (.nil second.output)

/-- Both source edges adopt their actual supplied original source-stage programs. -/
theorem original_program_caches :
    firstEdge.program = Local.Primitive.program firstStages
      (Exact.Reconstruction.exactReducedValue_disk 1 seed.chart)
      (Exact.Reconstruction.exactReducedValue_disk point first.chart) ∧
    secondEdge.program = Local.Primitive.program secondStages
      (Exact.Reconstruction.exactReducedValue_disk 1 seed.chart)
      (Exact.Reconstruction.exactReducedValue_disk point second.chart) :=
  ⟨Primitive.edge_program _ _ _ _ _ _ _, Primitive.edge_program _ _ _ _ _ _ _⟩

/-- Small-cell separation compares the actual sums of both retained original source-program paths. -/
def original_path_increments :
    Equivalence.NamedEquivalent firstPath.integralSum.name secondPath.integralSum.name :=
  Primitive.compare_ofCell first second firstPath secondPath cell (by decide)
    original_memberships.1 original_memberships.2

/-- Each original path still contains exactly its independently retained source program. -/
theorem original_path_programs : firstPath.programs = [firstEdge.program] ∧
    secondPath.programs = [secondEdge.program] := ⟨rfl, rfl⟩

/-- Read a genuine computed zero correction from identical original Gaussian lifts. -/
private def zeroCorrection := Lifted.Correction.ofDirections
  (Lifted.zero (parameter := 1) (by decide)) (Lifted.zero (parameter := 1) (by decide)) rfl

/-- Retain the original canonical source loop independently of the two target charts. -/
private def canonicalLoop := Circle.Logarithm.unitLoop seed

/-- Retain the exact signed source bank selected by the original zero geometric correction. -/
private def zeroBank := RefinementProgram.signedCopies zeroCorrection.value canonicalLoop.2.programs

/-- Cache the actual selected source-bank output once for reference construction and target matching. -/
private def zeroIncrement := RefinementProgram.outputSum zeroBank

/-- Construct the actual anchored reference from the original first chart and its retained canonical source bank. -/
private def zeroReference := Circle.Logarithm.reference first zeroCorrection seed canonicalLoop rfl zeroBank rfl
  zeroIncrement rfl

/-- The constructed reference retains the original factor and independent denominator guard. -/
theorem original_reference_guards : zeroReference.chart.factor = first.chart.factor ∧
    zeroReference.chart.denominatorApart.lowerSq = first.chart.denominatorApart.lowerSq := ⟨rfl, rfl⟩

/-- Every actual reference-output reading stays in the same original small source cell. -/
private theorem reference_member : Cell.CellMember cell zeroReference.output := by
  apply zeroReference.output_member cell reducedRadius 0 (reduced_bound zeroReference rfl)
  · intro candidate possible
    change ∃ left right : Canonical, left = 0 ∧ right = 0 ∧ candidate = left + right at possible
    obtain ⟨left, right, leftZero, rightZero, valueEq⟩ := possible
    rw [valueEq, leftZero, rightZero]
    decide
  · decide

/-- The constructed reference identifies the actual second chart's discrepancy using proved original memberships.

The integer is computed from the original lifts, the period comes from
the original canonical source path, and the supplied target keeps its
independent chart guard and original output. -/
def original_reference_transition : Equivalence.NamedEquivalent (Transition.transition first second).name
    (Coherent.Additive.Multiple.intMultiple zeroCorrection.value canonicalLoop.2.integralSum).name :=
  Circle.Logarithm.reference_transition_ofCell first second zeroCorrection seed canonicalLoop rfl zeroBank rfl
    zeroIncrement rfl zeroReference rfl cell (by decide) reference_member original_memberships.2

/-- The selected reference's zero multiplicity has no source occurrences, with no period-value assumption. -/
theorem original_reference_count : zeroBank.length = 0 := rfl

/-- Retain the exact positive request used by both original output inspections. -/
private def inspectionRadius : Rational := rationalLiteral 1 1024 (by decide)

/-- Cache one actual inspection of the constructed reference's original output. -/
private def referenceInspection := Inspection.request (State.initial zeroReference.output) inspectionRadius (by decide)

/-- Cache one actual inspection of the independently supplied target's original output. -/
private def targetInspection := Inspection.request (State.initial second.output) inspectionRadius (by decide)

/-- Cache the based reference view at the same already retained inspected source state. -/
private def referenceView := referenceInspection.based

/-- Cache the based target view at its own already retained inspected source state. -/
private def targetView := targetInspection.based

/-- Both viewed names keep their actual original inspection states literally. -/
theorem original_inspection_states : referenceView.name.state.source = referenceInspection.retained.source ∧
    targetView.name.state.source = targetInspection.retained.source := ⟨rfl, rfl⟩

/-- Both cached original enclosures pay their actual positive requests. -/
theorem original_inspection_accuracy : referenceInspection.ball.radiusSq < inspectionRadius ∧
    targetInspection.ball.radiusSq < inspectionRadius := ⟨referenceInspection.accurate, targetInspection.accurate⟩

/-- Original inspected output views derive the same actual target discrepancy without replacing either chart. -/
def original_inspected_reference_transition : Equivalence.NamedEquivalent (Transition.transition first second).name
    (Coherent.Additive.Multiple.intMultiple zeroCorrection.value canonicalLoop.2.integralSum).name :=
  Circle.Logarithm.reference_transition_ofCellViews first second zeroCorrection seed canonicalLoop rfl zeroBank rfl
    zeroIncrement rfl zeroReference rfl referenceView targetView
    referenceInspection.based_equivalent targetInspection.based_equivalent cell (by decide)
    (referenceInspection.based_member_of_original reference_member)
    (targetInspection.based_member_of_original original_memberships.2)

end TestPurelib.Approximation.Gaussian.Logarithm.Overlap
