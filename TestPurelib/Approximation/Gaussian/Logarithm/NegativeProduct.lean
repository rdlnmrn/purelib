module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Exact
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Examples.RationalFunctions.CircleQuarterTurning

/-!
# A negative product's retained nonzero logarithm correction

Two actual source quarters continue the original unit branch to minus one.
The two product occurrences keep that same branch and its six original
programs. Their twelve source occurrences have the same genuine finite
integrals as the independently retained canonical loop. Original path scans
compute the half turn; its actual product carry gives correction minus one.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.NegativeProduct

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Examples.RationalFunctions

/-- Retain the original exact unit anchor as the selected product branch. -/
private def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- The original first circle source begins at the same physical unit input. -/
private theorem firstPoint : (1 : Canonical) = (Circle.circle 1).point 0 := (Circle.circle_point_zero 1).symm

/-- Retain the first actual three-cell source quarter once. -/
private def first := Circle.Logarithm.quarter 1 (by decide) (seed.castExact firstPoint)

/-- The two actual source quarters meet on the positive imaginary axis. -/
private theorem middlePoint : (Circle.circle 1).point 1 =
    (Circle.circle Gaussian.Constants.imaginaryUnit).point 0 := by
  rewrite [Circle.circle_point_one, Circle.circle_point_zero, Gaussian.Basic.one_mul]
  rfl

/-- Retain the second actual source quarter and the original continued branch once. -/
private def second := Circle.Logarithm.quarter Gaussian.Constants.imaginaryUnit (by decide)
  (first.1.castExact middlePoint)

/-- The same actual half-circle source ends at the original negative unit. -/
private theorem lastPoint : (Circle.circle Gaussian.Constants.imaginaryUnit).point 1 = (-1 : Canonical) := by
  rewrite [Circle.circle_point_one]
  decide

/-- Both product inputs use the same original continued anchored chart at minus one. -/
private def negative := second.1.castExact lastPoint

/-- Retain the actual six-cell source path and its original anchored endpoints. -/
private def halfPath : PrimitivePath seed.output negative.output :=
  ((first.2.castEndpoints (seed.castExact_output firstPoint) rfl).append
    (second.2.castEndpoints (first.1.castExact_output middlePoint) rfl)).castEndpoints
      rfl (second.1.castExact_output lastPoint).symm

/-- The original half-circle path retains both actual three-cell program banks in their original order. -/
theorem half_programs : halfPath.programs = first.2.programs ++ second.2.programs := by
  rewrite (config := {transparency := .default})
    [halfPath, PrimitivePath.castEndpoints_programs, PrimitivePath.append_programs,
    PrimitivePath.castEndpoints_programs, PrimitivePath.castEndpoints_programs]
  rfl

/-- Each of the two actual source quarters reads the same three genuine finite Horner increments. -/
private theorem half_samples (stage : Nat) :
    halfPath.programs.map (fun program => (program.model stage).integralSample) =
      let entries := [Local.Horner.Sample.sample (⟨0, 1 / 3⟩ : Canonical) stage,
        Local.Horner.Sample.sample (⟨0, 3 / 11⟩ : Canonical) stage,
        Local.Horner.Sample.sample (⟨0, 1 / 5⟩ : Canonical) stage]
      entries ++ entries := by
  rewrite [half_programs, List.Map.map_append]
  exact congrArg₂ (fun left right : List Canonical => left ++ right)
    (Circle.Logarithm.quarter_samples 1 (by decide) (seed.castExact firstPoint) stage)
    (Circle.Logarithm.quarter_samples Gaussian.Constants.imaginaryUnit (by decide)
      (first.1.castExact middlePoint) stage)

/-- The original half-circle source retains six ordered program occurrences. -/
theorem half_length : halfPath.programs.length = 6 := by
  rewrite [half_programs, List.Append.length_append]
  have firstLength := Circle.Logarithm.quarter_programs_length 1 (by decide) (seed.castExact firstPoint)
  have secondLength := Circle.Logarithm.quarter_programs_length Gaussian.Constants.imaginaryUnit (by decide)
    (first.1.castExact middlePoint)
  change first.2.programs.length = 3 at firstLength
  change second.2.programs.length = 3 at secondLength
  rewrite [firstLength, secondLength]
  rfl

/-- Both actual source quarters admit the same original quotient differentials used by the independent scans. -/
theorem source_admissions :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared0.differential program window.1 window.2)
      first.2.programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission CircleQuarterTurning.prepared1.differential program window.1 window.2)
      second.2.programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] :=
  ⟨Circle.Logarithm.quarter_admission 1 (by decide) (seed.castExact firstPoint)
      CircleQuarterTurning.prepared0.differential,
    Circle.Logarithm.quarter_admission Gaussian.Constants.imaginaryUnit (by decide)
      (first.1.castExact middlePoint) CircleQuarterTurning.prepared1.differential⟩

/-- Retain both actual product-source occurrences without reconstructing either half-circle program bank. -/
private def productPrograms := RefinementProgram.copies 2 halfPath.programs

/-- The actual product-source bank keeps twelve ordered occurrences of the supplied original six programs. -/
theorem product_length : productPrograms.length = 12 := by
  rewrite [productPrograms, RefinementProgram.copies_length, half_length]
  rfl

/-- Retain the independently constructed original twelve-cell source period once. -/
private def period := Circle.Logarithm.unitLoop seed

/-- The two genuine product-source banks have the same finite scalar integrals as the retained canonical period.

Both sides keep their actual original source programs. This is a readback
of coefficient-derived finite integrals, independent of any exponential or
proposed geometric correction.
-/
private theorem period_samples (stage : Nat) :
    productPrograms.map (fun program => (program.model stage).integralSample) =
      period.2.programs.map (fun program => (program.model stage).integralSample) := by
  change (halfPath.programs ++ (halfPath.programs ++ [])).map _ = _
  rewrite [List.Map.map_append, List.Map.map_append, half_samples, period,
    Circle.Logarithm.unitLoop_samples]
  rfl

/-- The actual two half-circle source outputs add to the same independently retained canonical period output. -/
private def doubled_half_period : Equivalence.NamedEquivalent
    (CoherentNamed.add halfPath.integralSum halfPath.integralSum).name period.2.integralSum.name := by
  have bank := RefinementProgram.outputSum_equivalent_of_samples_eq productPrograms period.2.programs
    (fun stage => congrArg Gaussian.Norm.Sum.Basic.gaussianSum (period_samples stage))
  have copies := RefinementProgram.outputSum_copies halfPath.programs 2
  rewrite [← halfPath.integralSum_eq_outputSum] at copies
  have repeated : Equivalence.NamedEquivalent
      (Multiple.natMultiple 2 halfPath.integralSum).name
      (CoherentNamed.add halfPath.integralSum halfPath.integralSum).name :=
    Congruence.coherentAdd_respects halfPath.integralSum halfPath.integralSum
      (CoherentNamed.add halfPath.integralSum (CoherentNamed.Coherence.exact 0)) halfPath.integralSum
      (Equivalence.NamedEquivalent.refl _)
      (Arithmetic.Add.coherentAdd_zero_right halfPath.integralSum)
  have actual : Equivalence.NamedEquivalent (RefinementProgram.outputSum productPrograms).name
      period.2.integralSum.name := by
    rewrite [period.2.integralSum_eq_outputSum]
    exact bank
  exact repeated.symm.trans (copies.symm.trans actual)

/-- The actual unit seed's local Horner output and exact zero correction give its zero output. -/
private def seed_zero : Equivalence.NamedEquivalent seed.output.name (CoherentNamed.Coherence.exact 0).name :=
  (Arithmetic.Add.coherentAdd_zero_right _).trans (Chart.Primitive.localOutput_zero 1 seed.chart (by decide))

/-- Actual source reconstruction identifies the original negative branch with its retained half-circle output. -/
private def half_output : Equivalence.NamedEquivalent halfPath.integralSum.name negative.output.name :=
  (Arithmetic.Add.coherentAdd_zero_left halfPath.integralSum).symm.trans
    ((Congruence.coherentAdd_respects _ _ _ _ seed_zero.symm (Equivalence.NamedEquivalent.refl _)).trans
      halfPath.reconstruct)

/-- The original first two independently scanned quotient curves meet at the same physical imaginary-axis endpoint. -/
private theorem geometric_meeting :
    (Circle.circle 1).point CircleQuarterTurning.reduction0.1.interval.upper =
      (Circle.circle Gaussian.Constants.imaginaryUnit).point CircleQuarterTurning.reduction1.1.interval.lower := by
  rewrite [CircleQuarterTurning.reduction0.1.stop_eq, CircleQuarterTurning.reduction1.1.start_eq,
    CircleQuarterTurning.prepared0.edge_eq, CircleQuarterTurning.prepared1.edge_eq]
  exact middlePoint

/-- Adopt the same original two independent geometric reductions without rescanning either source quarter. -/
private def geometry := Turning.Join.ofMeeting CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
  geometric_meeting

/-- The first actual original endpoint sample retains its positive-real-axis direction. -/
private theorem initial_direction : CircleQuarterTurning.reduction0.1.traversal.initial.direction = Direction.one := by
  apply CircleQuarterTurning.reduction0.2.sample_direction_eq_of_position_eq
    _ ⟨Basic.le_refl _, CircleQuarterTurning.reduction0.1.interval.valid⟩
    CircleQuarterTurning.reduction0.1.traversal.initial Direction.one
  rewrite [CircleQuarterTurning.reduction0.1.start_eq, CircleQuarterTurning.prepared0.edge_eq]
  change (⟨((Circle.circle 1).point 0).re, ((Circle.circle 1).point 0).im⟩ : Pair Rational 1) = _
  rewrite [Circle.circle_point_zero]
  rfl

/-- The second actual original endpoint sample retains the negative-real-axis direction. -/
private theorem terminal_direction : CircleQuarterTurning.reduction1.1.traversal.terminal.direction =
    (Direction.one : Direction 1).opposite := by
  apply CircleQuarterTurning.reduction1.2.sample_direction_eq_of_position_eq
    _ ⟨CircleQuarterTurning.reduction1.1.interval.valid, Basic.le_refl _⟩
    CircleQuarterTurning.reduction1.1.traversal.terminal (Direction.one : Direction 1).opposite
  rewrite [CircleQuarterTurning.reduction1.1.stop_eq, CircleQuarterTurning.prepared1.edge_eq]
  change (⟨((Circle.circle Gaussian.Constants.imaginaryUnit).point 1).re,
    ((Circle.circle Gaussian.Constants.imaginaryUnit).point 1).im⟩ : Pair Rational 1) = _
  rewrite [lastPoint]
  decide

/-- The two actual original scans derive the positive half turn, including the endpoint axes and both cut counts. -/
private theorem half_turn : geometry.turn = Lifted.halfTurn (by decide) := by
  have reading := geometry.turn_readback
  rewrite [initial_direction, terminal_direction] at reading
  have counts : geometry.crossings = 0 := by
    change CircleQuarterTurning.reduction0.1.traversal.crossings +
      CircleQuarterTurning.reduction1.1.traversal.crossings = 0
    rewrite [CircleQuarterTurning.original_crossings.1, CircleQuarterTurning.original_crossings.2.1]
    rfl
  rewrite [counts] at reading
  change geometry.turn = Lifted.compose
    (Lifted.compose (Lifted.zero (by decide)).inverse (Lifted.halfTurn (by decide)))
    (Lifted.zero (by decide)) at reading
  exact reading.trans (by rewrite [Lifted.inverse_zero, Lifted.zero_compose, Lifted.compose_zero]; rfl)

/-- Retain the actual product of the two geometry-derived input lifts once. -/
private def productLift := Lifted.compose geometry.turn geometry.turn

/-- The retained product lift projects to the original selected unit product branch. -/
private theorem product_direction : productLift.direction =
    (Lifted.zero (by decide : (0 : Rational) < 1)).direction := by
  have reading := congrArg Lifted.direction (Lifted.halfTurn_compose (by decide : (0 : Rational) < 1))
  change (Lifted.compose geometry.turn geometry.turn).direction = _
  rewrite [half_turn]
  exact reading

/-- Keep the canonical first-factor endpoint lift on the same original geometric direction. -/
private def canonicalLeft := Lifted.positiveTurn geometry.turn.positive geometry.turn.direction

/-- Actual independent half-circle geometry identifies its retained lift with this canonical endpoint lift. -/
private theorem canonicalLeft_eq : canonicalLeft = geometry.turn := by
  apply Lifted.ext
  · rfl
  · change 0 = geometry.turn.winding
    rewrite [half_turn]
    rfl

/-- The same retained actual product also has its genuine canonical-factor composition provenance. -/
private theorem canonicalProduct : productLift = Lifted.compose canonicalLeft canonicalLeft := by
  rewrite [canonicalLeft_eq]
  rfl

/-- Keep the original canonical product target on the same actual product-direction cache. -/
private def canonicalTarget := Lifted.positiveTurn geometry.turn.positive productLift.direction

/-- Retain the original negative-input canonical carry correction without recomputing a product. -/
private def canonicalCorrection :=
  Lifted.ProductCorrection.ofProduct canonicalLeft canonicalLeft productLift canonicalTarget canonicalProduct rfl

/-- Read the actual factor-branch correction from its retained canonical endpoint lift. -/
private def factorCorrection := Lifted.Correction.ofDirections canonicalLeft geometry.turn rfl

/-- Retain the selected unit target's genuine same-direction correction from its canonical lift. -/
private def targetCorrection :=
  Lifted.Correction.ofDirections canonicalTarget (Lifted.zero (by decide)) product_direction

/-- Compute the signed product correction from the actual retained input lifts and product winding cache. -/
private def correction := Lifted.ProductCorrection.ofCorrections canonicalCorrection
  factorCorrection factorCorrection targetCorrection productLift rfl

/-- The original product carry computes minus one for the two negative-input branches. -/
theorem product_correction : correction.value = -1 := by
  have winding : productLift.winding = 1 := by
    change (Lifted.compose geometry.turn geometry.turn).winding = 1
    rewrite [half_turn]
    exact congrArg Lifted.winding (Lifted.halfTurn_compose (by decide : (0 : Rational) < 1))
  have base : canonicalCorrection.value = -1 := by
    have actual := canonicalCorrection.correction.value_eq
    change canonicalCorrection.value = 0 - productLift.winding at actual
    exact actual.trans (by rewrite [winding]; rfl)
  have factorZero : factorCorrection.value = 0 := by
    change geometry.turn.winding - canonicalLeft.winding = 0
    rewrite [half_turn]
    rfl
  have targetZero : targetCorrection.value = 0 := rfl
  have actual := Lifted.ProductCorrection.ofCorrections_value canonicalCorrection
    factorCorrection factorCorrection targetCorrection productLift rfl
  change correction.value = canonicalCorrection.value + targetCorrection.value -
    factorCorrection.value - factorCorrection.value at actual
  rewrite [base, targetZero, factorZero] at actual
  exact actual.trans (by decide)

/-- The geometry-computed product correction is nonzero even though the actual input product is the unit. -/
theorem product_correction_nonzero : correction.value ≠ 0 := by
  rewrite [product_correction]
  decide

/-- The actual two negative Gaussian inputs have the selected original positive-unit product. -/
theorem product_input : (-1 : Canonical) * (-1) = 1 := by decide

/-- Actual multiplication of the original exact input programs agrees operationally with the selected product input. -/
def product_input_output : Equivalence.NamedEquivalent
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact (-1))).name
    (CoherentNamed.Coherence.exact 1).name := by
  have result := Name.Coherent.Arithmetic.Product.Exact.exactMul_named_equivalent (-1) (-1)
  rewrite [product_input] at result
  exact result

/-- The actual product discrepancy is the signed original source period selected independently by geometric carry.

Source FTC and equal finite model sums identify the discrepancy with the
negative canonical period. The retained independent scans determine its
integer coefficient minus one; unit exponential does not determine it.
-/
def product_period : Equivalence.NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact (-1))
      (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact 1) negative negative seed).name
    (Multiple.intMultiple correction.value period.2.integralSum).name := by
  have sums := Congruence.coherentAdd_respects _ _ _ _ half_output half_output
  have periodMeaning := sums.symm.trans doubled_half_period
  have negativePeriod := coherentNeg_respects (CoherentNamed.add negative.output negative.output)
    period.2.integralSum periodMeaning
  have actual : Equivalence.NamedEquivalent
      (Chart.Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact (-1))
        (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact 1) negative negative seed).name
      (CoherentNamed.neg period.2.integralSum).name :=
    (Congruence.coherentAdd_respects _ _ _ _ seed_zero negativePeriod).trans
      (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.neg period.2.integralSum))
  rewrite [product_correction]
  exact actual.trans (Multiple.intMultiple_neg_one period.2.integralSum).symm

/-- The actual original negative-product discrepancy vanishes exactly at its geometry-selected coefficient zero. -/
theorem product_discrepancy_zero_iff :
    Equivalence.Zero.IsZero
      (Chart.Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact (-1))
        (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact 1) negative negative seed) ↔
      correction.value = 0 :=
  Circle.Logarithm.Period.isZero_iff_of_reading seed period.1 period.2 rfl _ correction.value product_period

/-- The geometry-selected negative source period makes the actual original product discrepancy operationally nonzero. -/
theorem product_discrepancy_nonzero :
    ¬ Equivalence.Zero.IsZero
      (Chart.Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact (-1))
        (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact 1) negative negative seed) :=
  fun zero => product_correction_nonzero (product_discrepancy_zero_iff.mp zero)

/-- The original negative-input product law holds exactly at its retained computed coefficient zero. -/
theorem product_law_iff :
    Nonempty (Equivalence.NamedEquivalent seed.output.name (CoherentNamed.add negative.output negative.output).name) ↔
      correction.value = 0 :=
  Circle.Logarithm.Period.equivalent_iff_of_reading seed period.1 period.2 rfl _ _ correction.value product_period

/-- The actual chosen negative-input logarithms fail the uncorrected product law by finite source-period separation. -/
theorem product_law_fails :
    Equivalence.NamedEquivalent seed.output.name (CoherentNamed.add negative.output negative.output).name → False :=
  fun same => product_correction_nonzero (product_law_iff.mp ⟨same⟩)

/-- The actual retained negative-product discrepancy has the unique geometry-selected signed source coefficient. -/
theorem product_period_unique (count : Int)
    (reading : Equivalence.NamedEquivalent
      (Chart.Transition.productBranchDiscrepancy (CoherentNamed.Coherence.exact (-1))
        (CoherentNamed.Coherence.exact (-1)) (CoherentNamed.Coherence.exact 1) negative negative seed).name
      (Multiple.intMultiple count period.2.integralSum).name) : count = correction.value :=
  Circle.Logarithm.Period.coefficient_unique_of_readings seed period.1 period.2 rfl _ count correction.value
    reading product_period

end TestPurelib.Approximation.Gaussian.Logarithm.NegativeProduct
