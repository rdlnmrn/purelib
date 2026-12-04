module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.RationalFunctions.Path.Polynomial
import Purelib.Tactic.QuotientFreeOmega

/-!
# Independent geometric correction of the original unit circle

The four supplied reductions retain the same four original circle curves,
quotient differentials and comparison caches. Actual original axis endpoints
join them. Their geometric turn and raw reading telescope independently of
the source integration programs. The return correction uses target minus
source, so its integer negates the actual covered path's crossing sum.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane

variable {firstPrepared : Turning.Prepared (circle 1) 0 1}
variable {secondPrepared : Turning.Prepared (circle Gaussian.Constants.imaginaryUnit) 0 1}
variable {thirdPrepared : Turning.Prepared (circle (-1)) 0 1}
variable {fourthPrepared : Turning.Prepared (circle (-Gaussian.Constants.imaginaryUnit)) 0 1}

/-- Compose the four same original axis-quarter reductions without reading any raw index or candidate winding. -/
@[expose] def unitTurn (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) : Lifted (1 : Rational) :=
  Lifted.compose (Lifted.compose first.turn second.turn) (Lifted.compose third.turn fourth.turn)

/-- The actual first two supplied original quotient curves meet at the same original upper axis. -/
private theorem first_meeting (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) :
    (circle 1).point first.1.interval.upper =
      (circle Gaussian.Constants.imaginaryUnit).point second.1.interval.lower := by
  rw [first.1.stop_eq, second.1.start_eq, firstPrepared.edge_eq, secondPrepared.edge_eq]
  change (circle 1).point 1 = (circle Gaussian.Constants.imaginaryUnit).point 0
  rw [circle_point_one, circle_point_zero, Gaussian.Basic.one_mul]

/-- The actual middle supplied original quotient curves meet at the same original negative-real axis. -/
private theorem second_meeting (second : Turning.Reduction secondPrepared kernel 1)
    (third : Turning.Reduction thirdPrepared kernel 1) :
    (circle Gaussian.Constants.imaginaryUnit).point second.1.interval.upper =
      (circle (-1)).point third.1.interval.lower := by
  rw [second.1.stop_eq, third.1.start_eq, secondPrepared.edge_eq, thirdPrepared.edge_eq]
  change (circle Gaussian.Constants.imaginaryUnit).point 1 = (circle (-1)).point 0
  rw [circle_point_one, circle_point_zero]
  decide

/-- The actual last two supplied original quotient curves meet at the same original lower axis. -/
private theorem third_meeting (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    (circle (-1)).point third.1.interval.upper =
      (circle (-Gaussian.Constants.imaginaryUnit)).point fourth.1.interval.lower := by
  rw [third.1.stop_eq, fourth.1.start_eq, thirdPrepared.edge_eq, fourthPrepared.edge_eq]
  change (circle (-1)).point 1 = (circle (-Gaussian.Constants.imaginaryUnit)).point 0
  rw [circle_point_one, circle_point_zero]
  decide

/-- The same fourth original quotient curve closes at the original first curve's positive-real axis. -/
private theorem close_meeting (fourth : Turning.Reduction fourthPrepared kernel 1)
    (first : Turning.Reduction firstPrepared kernel 1) :
    (circle (-Gaussian.Constants.imaginaryUnit)).point fourth.1.interval.upper =
      (circle 1).point first.1.interval.lower := by
  rw [fourth.1.stop_eq, first.1.start_eq, fourthPrepared.edge_eq, firstPrepared.edge_eq]
  change (circle (-Gaussian.Constants.imaginaryUnit)).point 1 = (circle 1).point 0
  rw [circle_point_one, circle_point_zero]
  decide

/-- The actual original four-quarter displacement is the integer read from its independent retained whole-path covers.

Every intermediate and closing normalized direction is identified through
an actual original quotient-curve endpoint equality. The count reads the
four supplied crossing caches; it is not supplied as a proposed integer.
-/
theorem unitTurn_readback (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    unitTurn first second third fourth = Lifted.integerTurns first.1.traversal.positive
      ((first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings)) := by
  let before := Turning.Join.ofMeeting first second (first_meeting first second)
  let after := Turning.Join.ofMeeting third fourth (third_meeting third fourth)
  have middle := (Turning.Join.ofMeeting second third (second_meeting second third)).middle_direction
  have closing := (Turning.Join.ofMeeting fourth first (close_meeting fourth first)).middle_direction
  change Lifted.compose before.turn after.turn = _
  rw [before.turn_readback, after.turn_readback, Lifted.compose_interchange, Lifted.integerTurns_compose,
    middle, Lifted.displacement_compose, closing, Lifted.inverse_compose, Lifted.zero_compose]
  rfl

/-- The four original raw programs equal four times the actual independently computed complete-turn winding. -/
theorem unitTurn_raw_eq (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    (firstPrepared.edge.doubledWinding + secondPrepared.edge.doubledWinding) +
      (thirdPrepared.edge.doubledWinding + fourthPrepared.edge.doubledWinding) =
        4 * (unitTurn first second third fourth).winding := by
  let before := Turning.Join.ofMeeting first second (first_meeting first second)
  let after := Turning.Join.ofMeeting third fourth (third_meeting third fourth)
  have firstRaw := before.raw_telescope
  have secondRaw := after.raw_telescope
  have middle := (Turning.Join.ofMeeting second third (second_meeting second third)).middle_phase
  have closing := (Turning.Join.ofMeeting fourth first (close_meeting fourth first)).middle_phase
  rw [before.raw_eq] at firstRaw
  rw [after.raw_eq] at secondRaw
  rw [unitTurn_readback]
  change _ = 4 * ((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings))
  dsimp only [Turning.Join.crossings] at firstRaw secondRaw
  omega0

/-- Adopt the supplied computed four-quarter lift and construct its signed return correction to the chosen zero branch.

The supplied equality relates that same cached lift to the four original
reduction readings. Only erased proof fields use the composition formula;
the actual correction reads the supplied direction and winding caches. -/
@[expose] def unitReturnCorrection (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurn first second third fourth) :
    Lifted.Correction turn (Lifted.zero first.1.traversal.positive) := by
  have directions := congrArg (fun turn : Lifted (1 : Rational) => turn.direction)
    (turn_eq.trans (unitTurn_readback first second third fourth))
  exact Lifted.Correction.ofDirections _ _ directions

/-- The retained signed return correction negates the same original independent covered crossing count. -/
theorem unitReturnCorrection_value (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurn first second third fourth) :
    (unitReturnCorrection first second third fourth turn turn_eq).value =
      -((first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings)) := by
  have retained := (unitReturnCorrection first second third fourth turn turn_eq).value_eq
  have winding := congrArg Lifted.winding (turn_eq.trans (unitTurn_readback first second third fourth))
  change _ = 0 - turn.winding at retained
  change turn.winding =
    (first.1.traversal.crossings + second.1.traversal.crossings) +
      (third.1.traversal.crossings + fourth.1.traversal.crossings) at winding
  omega0

/-- Compose the four retained original descending comparison views in actual reverse quarter order.

Each descending view adopts the same original whole-path comparison and its
original endpoint normalization caches. No new scan or proposed winding is
used to reverse the original geometric traversal.
-/
@[expose] def unitTurnReverse (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) : Lifted (1 : Rational) :=
  let last := Turn.Path.Winding.Reversal.ofComparison fourth.1
  let beforeLast := Turn.Path.Winding.Reversal.ofComparison third.1
  let afterFirst := Turn.Path.Winding.Reversal.ofComparison second.1
  let initial := Turn.Path.Winding.Reversal.ofComparison first.1
  Lifted.compose (Lifted.compose last.turn beforeLast.turn) (Lifted.compose afterFirst.turn initial.turn)

/-- The actual reversed original comparison word is the inverse of its original four-quarter displacement. -/
theorem unitTurnReverse_eq (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    unitTurnReverse first second third fourth = (unitTurn first second third fourth).inverse := by
  change Lifted.compose (Lifted.compose fourth.turn.inverse third.turn.inverse)
    (Lifted.compose second.turn.inverse first.turn.inverse) = _
  rw [unitTurn, Lifted.inverse_compose_eq, Lifted.inverse_compose_eq, Lifted.inverse_compose_eq]
  rw [Lifted.compose_comm fourth.turn.inverse third.turn.inverse,
    Lifted.compose_comm second.turn.inverse first.turn.inverse, Lifted.compose_comm]

/-- The genuine reversed displacement is the negative independent original whole-path crossing sum. -/
theorem unitTurnReverse_readback (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    unitTurnReverse first second third fourth = Lifted.integerTurns first.1.traversal.positive
      (-((first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings))) := by
  rw [unitTurnReverse_eq, unitTurn_readback]
  apply Lifted.compose_left_cancel (Lifted.integerTurns first.1.traversal.positive
    ((first.1.traversal.crossings + second.1.traversal.crossings) +
      (third.1.traversal.crossings + fourth.1.traversal.crossings)))
  rw [Lifted.compose_inverse, Lifted.integerTurns_compose]
  have cancelled : ((first.1.traversal.crossings + second.1.traversal.crossings) +
      (third.1.traversal.crossings + fourth.1.traversal.crossings)) +
      -((first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings)) = 0 := by omega0
  rw [cancelled]
  rfl

/-- The original reversed raw programs retain factor four and the actual clockwise displacement sign. -/
theorem unitTurnReverse_raw_eq (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    (fourthPrepared.edge.reverse.doubledWinding + thirdPrepared.edge.reverse.doubledWinding) +
      (secondPrepared.edge.reverse.doubledWinding + firstPrepared.edge.reverse.doubledWinding) =
        4 * (unitTurnReverse first second third fourth).winding := by
  have original := unitTurn_raw_eq first second third fourth
  rw [fourthPrepared.edge.doubledWinding_reverse, thirdPrepared.edge.doubledWinding_reverse,
    secondPrepared.edge.doubledWinding_reverse, firstPrepared.edge.doubledWinding_reverse]
  rw [unitTurn_readback] at original
  rw [unitTurnReverse_readback]
  change _ = 4 * -((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings))
  change _ = 4 * ((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings)) at original
  omega0

/-- Adopt the actual reversed original turn as a computed displacement correction from the chosen zero branch. -/
@[expose] def unitReverseCorrection (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurnReverse first second third fourth) :
    Lifted.Correction (Lifted.zero first.1.traversal.positive) turn := by
  have directions := congrArg (fun turn : Lifted (1 : Rational) => turn.direction)
    (turn_eq.trans (unitTurnReverse_readback first second third fourth))
  exact Lifted.Correction.ofDirections _ _ directions.symm

/-- The clockwise displacement correction reads the negative independently computed original crossing sum. -/
theorem unitReverseCorrection_value (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurnReverse first second third fourth) :
    (unitReverseCorrection first second third fourth turn turn_eq).value =
      -((first.1.traversal.crossings + second.1.traversal.crossings) +
        (third.1.traversal.crossings + fourth.1.traversal.crossings)) := by
  have retained := (unitReverseCorrection first second third fourth turn turn_eq).value_eq
  have winding := congrArg Lifted.winding (turn_eq.trans (unitTurnReverse_readback first second third fourth))
  change _ = turn.winding - 0 at retained
  change turn.winding = -((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings)) at winding
  omega0

/-- The four supplied original axis-quarter polynomial paths have their exact original raw sum four.

Each original preparation's retained edge equality identifies its actual
denominator-cleared original circle coefficients. The exact finite Cauchy
programs then compute the reading without constructing new comparisons.
-/
theorem unitRaw_eq (first : Turning.Prepared (circle 1) 0 1)
    (second : Turning.Prepared (circle Gaussian.Constants.imaginaryUnit) 0 1)
    (third : Turning.Prepared (circle (-1)) 0 1)
    (fourth : Turning.Prepared (circle (-Gaussian.Constants.imaginaryUnit)) 0 1) :
    (first.edge.doubledWinding + second.edge.doubledWinding) +
      (third.edge.doubledWinding + fourth.edge.doubledWinding) = 4 := by
  rw [first.edge_eq, second.edge_eq, third.edge_eq, fourth.edge_eq]
  decide

/-- Independent original whole-path comparisons on the four actual axis quarters have displacement winding one.

The supplied comparison caches determine the geometric turn. Its proved
original-path/raw agreement and the original finite raw computation identify
that retained winding; no candidate integer is an input.
-/
theorem unitTurn_winding (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) : (unitTurn first second third fourth).winding = 1 := by
  have agreement := unitTurn_raw_eq first second third fourth
  rw [unitRaw_eq firstPrepared secondPrepared thirdPrepared fourthPrepared] at agreement
  omega0

/-- The actual four original axis-quarter reductions give precisely one positive lifted full turn. -/
theorem unitTurn_eq_fullTurn (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    unitTurn first second third fourth = Lifted.fullTurn first.1.traversal.positive := by
  apply Lifted.ext
  · rw [unitTurn_readback]
    rfl
  · exact unitTurn_winding first second third fourth

/-- The same original descending comparisons have actual clockwise displacement winding minus one. -/
theorem unitTurnReverse_winding (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    (unitTurnReverse first second third fourth).winding = -1 := by
  have forward := unitTurn_winding first second third fourth
  rw [unitTurn_readback] at forward
  rw [unitTurnReverse_readback]
  change -((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings)) = -1
  change ((first.1.traversal.crossings + second.1.traversal.crossings) +
    (third.1.traversal.crossings + fourth.1.traversal.crossings)) = 1 at forward
  omega0

/-- The same computed clockwise lift is exactly one negative full turn, including its original included cut ray. -/
theorem unitTurnReverse_eq_integerTurns (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) :
    unitTurnReverse first second third fourth = Lifted.integerTurns first.1.traversal.positive (-1) := by
  apply Lifted.ext
  · rw [unitTurnReverse_readback]
    rfl
  · exact unitTurnReverse_winding first second third fourth

/-- The geometry-selected displacement correction of the actual supplied clockwise lift is minus one. -/
theorem unitReverseCorrection_eq_neg_one (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurnReverse first second third fourth) :
    (unitReverseCorrection first second third fourth turn turn_eq).value = -1 := by
  have actual : turn.winding = -1 :=
    (congrArg Lifted.winding turn_eq).trans (unitTurnReverse_winding first second third fourth)
  have retained := (unitReverseCorrection first second third fourth turn turn_eq).value_eq
  change _ = turn.winding - 0 at retained
  omega0

/-- The original positive-loop terminal-to-zero return correction is minus one. -/
theorem unitReturnCorrection_eq_neg_one (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurn first second third fourth) :
    (unitReturnCorrection first second third fourth turn turn_eq).value = -1 := by
  have actual : turn.winding = 1 :=
    (congrArg Lifted.winding turn_eq).trans (unitTurn_winding first second third fourth)
  have retained := (unitReturnCorrection first second third fourth turn turn_eq).value_eq
  change _ = 0 - turn.winding at retained
  omega0

/-- Reversing the supplied original clockwise displacement correction gives return correction plus one.

The supplied correction cache is retained literally. Its equality to the
original geometric constructor is used only to prove its selected winding;
the existing correction reversal reads that same cached integer.
-/
theorem unitReverseCorrection_reverse_eq_one (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (turn : Lifted (1 : Rational))
    (turn_eq : turn = unitTurnReverse first second third fourth)
    (correction : Lifted.Correction (Lifted.zero first.1.traversal.positive) turn)
    (_correction_eq : correction = unitReverseCorrection first second third fourth turn turn_eq) :
    correction.reverse.value = 1 := by
  have actual : turn.winding = -1 :=
    (congrArg Lifted.winding turn_eq).trans (unitTurnReverse_winding first second third fourth)
  have retained := correction.reverse.value_eq
  change _ = 0 - turn.winding at retained
  omega0

end Purelib.RationalFunctions.Curve.Canonical.Circle

end
