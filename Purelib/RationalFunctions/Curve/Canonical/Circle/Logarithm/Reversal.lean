module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.Integration.Path.Primitive.Reversal
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Append
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Genuine clockwise source admissions on the original circle

The descending restoring expression and its actual quotient derivative
parameterize the same original supplied circle in reverse. Genuine reversed
source cells retain their original model observations and whole-cell payment.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Geometry.Rational.Plane
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction.Order

variable {firstPrepared : RationalCurve.Turning.Prepared (circle 1) 0 1}
variable {secondPrepared : RationalCurve.Turning.Prepared (circle Gaussian.Constants.imaginaryUnit) 0 1}
variable {thirdPrepared : RationalCurve.Turning.Prepared (circle (-1)) 0 1}
variable {fourthPrepared : RationalCurve.Turning.Prepared (circle (-Gaussian.Constants.imaginaryUnit)) 0 1}

/-- Read the actual turning differential on the supplied original circle along a descending restoring window.

The same original circle point and supplied cached tangent are read at the
actual rational map value. Its genuine quotient derivative scales that
tangent; the oriented differential is not assigned from a desired period.
-/
@[expose] def reversedRestoredTurning (base : Canonical) (differential : RationalCurve.Differential (circle base))
    (anchor stop parameter : Rational) : Rational :=
  let map := Parameter.restoreReverse anchor stop
  let time := (map.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re
  let derivative := (map.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)).re
  Turn.Differential.eta
    (⟨((circle base).point time).re, ((circle base).point time).im⟩ : Pair Rational 1)
    (Pair.scale derivative ⟨(differential.tangent time).re, (differential.tangent time).im⟩)

/-- The genuine descending-map differential is minus the original window width times the same original restored form. -/
theorem reversedRestoredTurning_eq (base : Canonical) (differential : RationalCurve.Differential (circle base))
    (anchor stop parameter : Rational) (guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0) :
    reversedRestoredTurning base differential anchor stop parameter =
      -(stop * restoredTurning base differential anchor ((1 - parameter) * stop)) := by
  dsimp only [reversedRestoredTurning]
  rw [Parameter.restoreReverse_eval anchor stop parameter guard,
    Parameter.restore_eval anchor _ guard, Turn.Differential.tangent_scale,
    Parameter.restoreReverse_derivative_original anchor stop parameter guard]
  dsimp only [Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate]
  change ((-stop) * ((Parameter.restore anchor).derivativeEval
      (Gaussian.Cast.Path.ofCoordinate ((1 - parameter) * stop))).re -
      0 * ((Parameter.restore anchor).derivativeEval
        (Gaussian.Cast.Path.ofCoordinate ((1 - parameter) * stop))).im) * _ = _
  dsimp only [restoredTurning]
  ring1

/-- Whole-cell admission to the actual descending restoring map on the supplied original circle.

Both actual rational-map domains are retained: the descending expression at
the current source point and the original restoring expression at its
complementary point. The target is the genuine scaled original tangent,
and every actual model cell pays its own original weighted allowance.
-/
abbrev ReversedRestoredAdmission {base : Canonical} (differential : RationalCurve.Differential (circle base))
    (program : RefinementProgram) (anchor stop : Rational) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    (Parameter.restoreReverse anchor stop).Defined (Gaussian.Cast.Path.ofCoordinate parameter) ∧
      (Parameter.restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate ((1 - parameter) * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Gaussian.Cast.Path.ofCoordinate parameter) -
            (⟨0, reversedRestoredTurning base differential anchor stop parameter⟩ : Canonical)) ≤
          cell.weightedAllowance

/-- Actual whole-cell source admission reverses along the genuine descending rational map with unchanged payment. -/
theorem restored_admission_reversed {base : Canonical} {differential : RationalCurve.Differential (circle base)}
    {program : RefinementProgram} {anchor stop : Rational}
    (admission : RestoredAdmission differential program anchor stop) :
    ReversedRestoredAdmission differential program.reverseParameter anchor stop := by
  intro depth parameter lower upper
  have reversedLower := Arithmetic.sub_nonneg_direct upper
  have reversedUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  have original := admission depth (1 - parameter) reversedLower reversedUpper
  have guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0 := by
    intro zero
    apply original.1
    rw [Parameter.restore_denominator, zero]
    rfl
  refine ⟨Parameter.restoreReverse_defined anchor stop parameter guard, original.1, ?_⟩
  intro cell member
  change cell ∈ (program.model depth).cells.reverse.map
    Integration.Polynomial.Gaussian.Cell.Basic.CellModel.reverseParameter at member
  obtain ⟨source, sourceMember, cellEq⟩ := Data.List.Map.mem_map.mp member
  have actual := original.2 source ((Data.List.Reverse.mem_reverse _).mp sourceMember)
  cases cellEq
  have coordinate : Gaussian.Cast.Path.ofCoordinate (1 - parameter) =
      (1 : Canonical) - Gaussian.Cast.Path.ofCoordinate parameter := by
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) = 0 - 0
      decide
  rw [coordinate, Gaussian.Norm.Basic.normSq_eq_canonical] at actual
  have reversed := source.reverseParameter_weighted_error
    (Gaussian.Cast.Path.ofCoordinate parameter)
    (⟨0, stop * restoredTurning base differential anchor ((1 - parameter) * stop)⟩ : Canonical) actual
  rw [Gaussian.Norm.Basic.normSq_eq_canonical, reversedRestoredTurning_eq _ _ _ _ _ guard]
  exact reversed

/-- Reverse the same three original restored-window admissions in their actual source-program order. -/
private theorem reversed_three {base : Canonical} (differential : RationalCurve.Differential (circle base))
    {programs : List RefinementProgram}
    (admission : List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      programs [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      ReversedRestoredAdmission differential program window.1 window.2)
      (programs.reverse.map RefinementProgram.reverseParameter) [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] := by
  cases admission with
  | cons first tail =>
    cases tail with
    | cons second tail =>
      cases tail with
      | cons third tail =>
        cases tail
        exact .cons (restored_admission_reversed third)
          (.cons (restored_admission_reversed second) (.cons (restored_admission_reversed first) .nil))

/-- The actual reversed original quarter retains all three source programs and their descending-map admissions. -/
theorem quarter_reversed_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (source : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact ((circle base).point 0)))
    (differential : RationalCurve.Differential (circle base)) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      ReversedRestoredAdmission differential program window.1 window.2)
      (quarter base baseNonzero source).2.reverseParameter.programs
      [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] := by
  rw [PrimitivePath.reverseParameter_programs]
  exact reversed_three differential (quarter_admission base baseNonzero source differential)

/-- Every original quarter point is covered by one of the same original windows in its genuine descending parameter.

The witness complements the original computed source parameter. It retains
the same original restoring window and proves the actual descending map's
domain and exact original target reading.
-/
theorem quarter_reversed_covers (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ∃ window : Rational × Rational, window ∈ [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
        (Parameter.restoreReverse window.1 window.2).Defined (Gaussian.Cast.Path.ofCoordinate parameter) ∧
        (Parameter.restoreReverse window.1 window.2).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
          Gaussian.Cast.Path.ofCoordinate time := by
  obtain ⟨window, member, parameter, insideLower, insideUpper, domain, reading⟩ := quarter_covers time lower upper
  have reverseLower := Arithmetic.sub_nonneg_direct insideUpper
  have reverseUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct insideLower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  have involution : 1 - (1 - parameter) = parameter := by ring1
  have guard : 1 - window.1 * ((1 - (1 - parameter)) * window.2) ≠ 0 := by
    rw [involution]
    intro zero
    apply domain
    rw [Parameter.restore_denominator, zero]
    rfl
  refine ⟨window, (Data.List.Reverse.mem_reverse _).mpr member, 1 - parameter, reverseLower, reverseUpper,
    Parameter.restoreReverse_defined _ _ _ guard, ?_⟩
  rw [Parameter.restoreReverse_eval _ _ _ guard, involution]
  exact reading

/-- Every actual descending restoring-map point stays nonzero on the same original circle with nonzero original base. -/
theorem reversedRestored_point_nonzero (base : Canonical) (baseNonzero : base ≠ 0)
    (anchor stop parameter : Rational) :
    (circle base).point ((Parameter.restoreReverse anchor stop).eval
      (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0 :=
  point_nonzero base baseNonzero _

/-- All twelve genuine reversed original loop programs retain their same four original circle differentials.

The exact program word reverses quarter order and each quarter's three
original restoring windows. Every source program is the actual parameter
reversal of its retained original, rather than a scaled forward integrand.
-/
theorem unitLoop_reversed_admission (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (firstDifferential : RationalCurve.Differential (circle 1))
    (secondDifferential : RationalCurve.Differential (circle Gaussian.Constants.imaginaryUnit))
    (thirdDifferential : RationalCurve.Differential (circle (-1)))
    (fourthDifferential : RationalCurve.Differential (circle (-Gaussian.Constants.imaginaryUnit))) :
    ∃ first second third fourth : List RefinementProgram,
      (unitLoop seed).2.reverseParameter.programs = (fourth ++ third) ++ (second ++ first) ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        ReversedRestoredAdmission firstDifferential program window.1 window.2)
        first [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        ReversedRestoredAdmission secondDifferential program window.1 window.2)
        second [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        ReversedRestoredAdmission thirdDifferential program window.1 window.2)
        third [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] ∧
      List.Forall₂ (fun program (window : Rational × Rational) =>
        ReversedRestoredAdmission fourthDifferential program window.1 window.2)
        fourth [(2 / 3, 1 / 5), (1 / 3, 3 / 11), (0, 1 / 3)] := by
  obtain ⟨first, second, third, fourth, word, firstAdmission, secondAdmission, thirdAdmission, fourthAdmission⟩ :=
    unitLoop_admission seed firstDifferential secondDifferential thirdDifferential fourthDifferential
  refine ⟨first.reverse.map RefinementProgram.reverseParameter, second.reverse.map RefinementProgram.reverseParameter,
    third.reverse.map RefinementProgram.reverseParameter, fourth.reverse.map RefinementProgram.reverseParameter,
    ?_, reversed_three _ firstAdmission, reversed_three _ secondAdmission,
    reversed_three _ thirdAdmission, reversed_three _ fourthAdmission⟩
  rw [PrimitivePath.reverseParameter_programs, word, Data.List.Reverse.reverse_append,
    Data.List.Reverse.reverse_append, Data.List.Reverse.reverse_append, Data.List.Map.map_append,
    Data.List.Map.map_append, Data.List.Map.map_append]
  exact (Data.List.Append.append_assoc _ _ _).symm

/-- Normalize a supplied genuine clockwise source path by its independently selected original geometric correction.

The original loop result, actual reversed primitive path, cached geometric
turn and computed correction are all supplied. Their exact constructor
equalities establish provenance using erased proofs. Operational endpoint
FTC on those same supplied paths gives the negative original source period;
the actual original comparison caches derive its multiplier minus one.
-/
def unitLoop_reversed_period (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (_canonical : loop = unitLoop seed)
    (reversed : PrimitivePath loop.1.output seed.output) (_reversed_eq : reversed = loop.2.reverseParameter)
    (first : RationalCurve.Turning.Reduction firstPrepared kernel 1)
    (second : RationalCurve.Turning.Reduction secondPrepared kernel 1)
    (third : RationalCurve.Turning.Reduction thirdPrepared kernel 1)
    (fourth : RationalCurve.Turning.Reduction fourthPrepared kernel 1)
    (turn : Turn.Lifted (1 : Rational)) (turn_eq : turn = unitTurnReverse first second third fourth)
    (correction : Turn.Lifted.Correction (Turn.Lifted.zero first.1.traversal.positive) turn)
    (correction_eq : correction = unitReverseCorrection first second third fourth turn turn_eq) :
    Equivalence.NamedEquivalent reversed.integralSum.name
      (Coherent.Additive.Multiple.intMultiple correction.value loop.2.integralSum).name := by
  have count : correction.value = -1 :=
    (congrArg (fun retained : Turn.Lifted.Correction (Turn.Lifted.zero first.1.traversal.positive) turn =>
      retained.value) correction_eq).trans (unitReverseCorrection_eq_neg_one first second third fourth turn turn_eq)
  have selected : Equivalence.NamedEquivalent
      (Coherent.Additive.Multiple.intMultiple correction.value loop.2.integralSum).name
      (CoherentNamed.neg loop.2.integralSum).name :=
    count.symm ▸ Coherent.Additive.Multiple.intMultiple_neg_one loop.2.integralSum
  exact (loop.2.integralSum_reverse_endpoints reversed).trans selected.symm

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

end
