module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Reversal
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Examples.RationalFunctions.CircleQuarterTurning

/-!
# Actual clockwise circle source programs and independent period correction

The retained canonical loop's actual source path is reversed from its
continued terminal branch to its original seed. The same original circle
comparison caches independently select the clockwise integer. Its source
period and return correction carry the two different signs explicitly.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.CircleClockwise

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.RationalFunctions

/-- Adopt the original unit anchor under its exact original unit-input index. -/
private def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (1 : Canonical)) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- Retain the original canonical twelve-program source loop and its actual terminal anchored branch once. -/
private def source := Circle.Logarithm.unitLoop seed

/-- Reverse the actual retained original path from its terminal output to its original seed output. -/
private def clockwise : PrimitivePath source.1.output seed.output :=
  source.2.reverseParameter

/-- Read the genuine descending original comparison views in reverse quarter order without any additional scan. -/
private def turning := Circle.unitTurnReverse CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
  CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3

/-- Read the displacement correction from the same retained actual clockwise geometric lift. -/
private def correction : Lifted.Correction (Lifted.zero (by decide)) turning :=
  Circle.unitReverseCorrection CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 turning rfl

/-- Read the opposite correction for returning from the actual clockwise terminal lift to the original zero branch. -/
private def returnCorrection := correction.reverse

/-- The clockwise source bank retains all twelve original source-program occurrences in reverse order. -/
theorem original_program_count : clockwise.programs.length = 12 := by
  change source.2.reverseParameter.programs.length = 12
  rw [PrimitivePath.reverseParameter_programs, Data.List.Map.length_map, Data.List.Reverse.length_reverse]
  exact Circle.Logarithm.unitLoop_programs_length _

/-- Actual reversed model integrals read each original retained source stage in descending window and quarter order. -/
theorem original_model_readings (depth : Nat) :
    clockwise.programs.map (fun program => (program.model depth).integralSample) =
      let entries := [-Local.Horner.Sample.sample (⟨0, 1 / 5⟩ : Canonical) depth,
        -Local.Horner.Sample.sample (⟨0, 3 / 11⟩ : Canonical) depth,
        -Local.Horner.Sample.sample (⟨0, 1 / 3⟩ : Canonical) depth]
      ((entries ++ entries) ++ entries) ++ entries := by
  change source.2.reverseParameter.programs.map (fun program => (program.model depth).integralSample) = _
  rw [PrimitivePath.reverseParameter_samples]
  change ((Circle.Logarithm.unitLoop seed).2.programs.map
    (fun program => (program.model depth).integralSample)).reverse.map (fun sample => -sample) = _
  rw [Circle.Logarithm.unitLoop_samples]
  rfl

/-- Independent original whole-path comparison caches derive the actual clockwise displacement minus one. -/
theorem original_clockwise_turn : turning = Lifted.integerTurns (by decide) (-1) := by
  rw [turning, Circle.unitTurnReverse_eq]
  change CircleQuarterTurning.turning.inverse = _
  rw [CircleQuarterTurning.original_full_turn]
  apply Lifted.ext <;> decide

/-- The independently computed clockwise displacement correction is minus one. -/
theorem original_clockwise_integer : correction.value = -1 := by
  exact Circle.unitReverseCorrection_eq_neg_one CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 turning rfl

/-- The independently computed correction returning to the zero branch is plus one. -/
theorem original_return_integer : returnCorrection.value = 1 := by
  exact Circle.unitReverseCorrection_reverse_eq_one CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 turning rfl correction rfl

/-- The actual reversed original Cauchy programs have raw reading minus four with the original normalization. -/
theorem original_raw :
    (CircleQuarterTurning.prepared3.edge.reverse.doubledWinding +
      CircleQuarterTurning.prepared2.edge.reverse.doubledWinding) +
      (CircleQuarterTurning.prepared1.edge.reverse.doubledWinding +
        CircleQuarterTurning.prepared0.edge.reverse.doubledWinding) = -4 := by
  have retained := Circle.unitTurnReverse_raw_eq CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
  change _ = 4 * turning.winding at retained
  rw [original_clockwise_turn] at retained
  exact retained

/-- The genuine reversed twelve-program path has the negative original canonical source-period output. -/
def original_negative_period : Equivalence.NamedEquivalent clockwise.integralSum.name
    (CoherentNamed.neg source.2.integralSum).name := source.2.integralSum_reverse_endpoints clockwise

/-- Its operational period is the multiple selected by the independently scanned clockwise displacement correction.

The left side is the actual reversed primitive path, with reversed cells,
coefficient substitutions, observations and source endpoint certificates.
The right side uses the original canonical source-period output and the
integer derived from the original geometric comparison caches.
-/
def original_clockwise_period : Equivalence.NamedEquivalent clockwise.integralSum.name
    (Coherent.Additive.Multiple.intMultiple correction.value source.2.integralSum).name :=
  Circle.Logarithm.unitLoop_reversed_period seed source rfl clockwise rfl
    CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
    CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3 turning rfl correction rfl

/-- The actual clockwise programs admit the four supplied original derivative banks throughout all their cells. -/
theorem original_whole_cell_admission :
    ∃ first second third fourth : List Integration.Program.Gaussian.Basic.RefinementProgram,
      clockwise.programs = (fourth ++ third) ++ (second ++ first) ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.ReversedRestoredAdmission CircleQuarterTurning.prepared0.differential
          program window.1 window.2) first [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.ReversedRestoredAdmission CircleQuarterTurning.prepared1.differential
          program window.1 window.2) second [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.ReversedRestoredAdmission CircleQuarterTurning.prepared2.differential
          program window.1 window.2) third [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        Circle.Logarithm.ReversedRestoredAdmission CircleQuarterTurning.prepared3.differential
          program window.1 window.2) fourth [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] :=
  Circle.Logarithm.unitLoop_reversed_admission seed
    CircleQuarterTurning.prepared0.differential CircleQuarterTurning.prepared1.differential
    CircleQuarterTurning.prepared2.differential CircleQuarterTurning.prepared3.differential

/-- Every original rational quarter point has a computed parameter in one actual descending source window. -/
theorem original_quarter_coverage (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ∃ window : Rational × Rational, window ∈ [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
        (Circle.Parameter.restoreReverse window.1 window.2).Defined (Gaussian.Cast.Path.ofCoordinate parameter) ∧
        (Circle.Parameter.restoreReverse window.1 window.2).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
          Gaussian.Cast.Path.ofCoordinate time := Circle.Logarithm.quarter_reversed_covers time lower upper

/-- The true descending source windows meet at the original axes and intermediate original circle parameters. -/
theorem original_descending_windows :
    (Circle.Parameter.restoreReverse (2 / 3) (1 / 5)).eval 0 = (1 : Canonical) ∧
    (Circle.Parameter.restoreReverse (2 / 3) (1 / 5)).eval 1 = (⟨2 / 3, 0⟩ : Canonical) ∧
    (Circle.Parameter.restoreReverse (1 / 3) (3 / 11)).eval 0 = (⟨2 / 3, 0⟩ : Canonical) ∧
    (Circle.Parameter.restoreReverse (1 / 3) (3 / 11)).eval 1 = (⟨1 / 3, 0⟩ : Canonical) ∧
    (Circle.Parameter.restoreReverse 0 (1 / 3)).eval 0 = (⟨1 / 3, 0⟩ : Canonical) ∧
    (Circle.Parameter.restoreReverse 0 (1 / 3)).eval 1 = (0 : Canonical) := by decide

/-- A nonterminal source point has the genuine negative quotient derivative of its actual descending restoring map. -/
theorem original_descending_derivative :
    (Circle.Parameter.restoreReverse (2 / 3) (1 / 5)).derivativeEval 0 = (⟨-(5 / 13), 0⟩ : Canonical) := by decide

end TestPurelib.Approximation.Gaussian.Logarithm.CircleClockwise
