module

import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original single-cut cover regressions

The actual linear imaginary coordinates cross either real half-axis in both
orientations. Exact strict whole-cell certificates retain the original
constant real coordinate. A split at the actual zero parameter exercises the
included positive-cut endpoint convention without reading any raw index.
-/

namespace TestPurelib.Geometry.Rational.TurningCuts

open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn

/-- Retain the original parameter interval on both sides of the actual imaginary zero. -/
private def interval : Interval.Bounds := ⟨-1, 1, by decide⟩

/-- The original positive-real strip retains its actual imaginary orientation in the coordinate table. -/
private def positiveEdge (reverseImaginary : Bool) : PolynomialEdge :=
  ⟨⟨[1]⟩, ⟨[if reverseImaginary then -1 else 1, 0]⟩, -1, 1⟩

/-- The original negative-real strip keeps the same actual imaginary coordinate orientation and distinct real table. -/
private def negativeEdge (reverseImaginary : Bool) : PolynomialEdge :=
  ⟨⟨[-1]⟩, ⟨[if reverseImaginary then -1 else 1, 0]⟩, -1, 1⟩

/-- The actual positive strip has one strict original real-coordinate certificate over the entire retained interval. -/
private def positiveCell (reverseImaginary : Bool) : Path.HalfPlane (positiveEdge reverseImaginary) interval :=
  .real ⟨0, by decide, by dsimp only [positiveEdge]; decide⟩

/-- The actual negative strip retains its own strict whole-cell real-coordinate certificate. -/
private def negativeCell (reverseImaginary : Bool) : Path.HalfPlane (negativeEdge reverseImaginary) interval :=
  .real ⟨0, by decide, by dsimp only [negativeEdge]; decide⟩

/-- Retain the original positive strip's whole-cell cover without constructing any raw reading. -/
private def positiveCover (reverseImaginary : Bool) : Path.Cover (positiveEdge reverseImaginary) interval :=
  .cell (positiveCell reverseImaginary)

/-- Retain the complete actual negative strip cover. -/
private def negativeCover (reverseImaginary : Bool) : Path.Cover (negativeEdge reverseImaginary) interval :=
  .cell (negativeCell reverseImaginary)

/-- The actual original strip coordinate table has the retained single-cut sign at every original rational parameter. -/
private theorem imaginary_sign (reverseImaginary : Bool) (time : Rational) :
    Sign.ofCoordinate ((positiveEdge reverseImaginary).imagPart.eval time) = Path.cutSign reverseImaginary 0 time := by
  have subtractZero : time - 0 = time := by ring1
  cases reverseImaginary with
  | false =>
      have actual : (positiveEdge false).imagPart.eval time = time := by
        change (0 * time + 1) * time + 0 = time
        ring1
      rewrite [actual]
      change Sign.ofCoordinate time = Sign.ofCoordinate (time - 0)
      exact congrArg Sign.ofCoordinate subtractZero.symm
  | true =>
      have actual : (positiveEdge true).imagPart.eval time = -time := by
        change (0 * time + -1) * time + 0 = -time
        ring1
      rewrite [actual]
      change Sign.ofCoordinate (-time) = Sign.ofCoordinate (-(time - 0))
      exact congrArg (fun value => Sign.ofCoordinate (-value)) subtractZero.symm

/-- The actual original positive strip's forward geometric count is one, derived from its whole-cell certificate. -/
theorem original_forward_count : (positiveCover false).crossings = 1 := by
  have actual := (positiveCover false).crossings_of_positiveCut false 0
    (fun time _ => imaginary_sign false time) (by decide)
  exact actual.trans (by decide)

/-- Reversing the actual imaginary orientation gives the original negative geometric crossing count. -/
theorem original_reversed_count : (positiveCover true).crossings = -1 := by
  have actual := (positiveCover true).crossings_of_positiveCut true 0
    (fun time _ => imaginary_sign true time) (by decide)
  exact actual.trans (by decide)

/-- Both actual negative-real strip orientations have zero positive-cut crossings despite crossing the negative axis. -/
theorem original_negative_axis_counts : (negativeCover false).crossings = 0 ∧ (negativeCover true).crossings = 0 := by
  constructor
  · exact (negativeCover false).crossings_of_negativeCut false 0 (fun time _ => imaginary_sign false time) (by decide)
  · exact (negativeCover true).crossings_of_negativeCut true 0 (fun time _ => imaginary_sign true time) (by decide)

/-- Retain the actual original left half-cell with its included zero parameter endpoint. -/
private def leftCover (reverseImaginary : Bool) : Path.Cover (positiveEdge reverseImaginary)
    (⟨-1, 0, by decide⟩ : Interval.Bounds) :=
  .cell (.real ⟨0, by decide, by dsimp only [positiveEdge]; decide⟩)

/-- Retain the same original coordinate tables in the right half-cell beginning at the actual positive-cut endpoint. -/
private def rightCover (reverseImaginary : Bool) : Path.Cover (positiveEdge reverseImaginary)
    (⟨0, 1, by decide⟩ : Interval.Bounds) :=
  .cell (.real ⟨0, by decide, by dsimp only [positiveEdge]; decide⟩)

/-- Retain the two original certificates and their actual shared cut parameter in one original split cover. -/
private def splitCover (reverseImaginary : Bool) : Path.Cover (positiveEdge reverseImaginary) interval :=
  .split 0 (by decide) (by decide) (leftCover reverseImaginary) (rightCover reverseImaginary)

/-- The actual included-axis endpoint contributes to the proper original side of the split in each orientation. -/
theorem original_axis_partition_counts : (leftCover false).crossings = 1 ∧ (rightCover false).crossings = 0 ∧
    (leftCover true).crossings = 0 ∧ (rightCover true).crossings = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((leftCover false).crossings_of_positiveCut false 0
      (fun time _ => imaginary_sign false time) (by decide)).trans (by decide)
  · exact ((rightCover false).crossings_of_positiveCut false 0
      (fun time _ => imaginary_sign false time) (by decide)).trans (by decide)
  · exact ((leftCover true).crossings_of_positiveCut true 0
      (fun time _ => imaginary_sign true time) (by decide)).trans (by decide)
  · exact ((rightCover true).crossings_of_positiveCut true 0
      (fun time _ => imaginary_sign true time) (by decide)).trans (by decide)

/-- The original cached split words telescope to the same forward and reversed counts while retaining their actual
cut. -/
theorem original_split_counts : (splitCover false).crossings = 1 ∧ (splitCover true).crossings = -1 := by
  constructor
  · exact ((splitCover false).crossings_of_positiveCut false 0
      (fun time _ => imaginary_sign false time) (by decide)).trans (by decide)
  · exact ((splitCover true).crossings_of_positiveCut true 0
      (fun time _ => imaginary_sign true time) (by decide)).trans (by decide)

end TestPurelib.Geometry.Rational.TurningCuts
