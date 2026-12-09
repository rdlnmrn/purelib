module

public import Purelib.Polynomial.Winding.Polygon.Coordinate
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Comparison.Dominance
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Removing close intermediate vertices from coordinate walks

A quantitative comparison replaces two consecutive coordinate segments by
one direct segment. The original two segment floors and endpoint gap pay
the synchronized comparisons; their endpoint corrections cancel exactly.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)

/-- Two synchronized comparisons through a stationary target preserve the original two segment indices.

The unchanged initial and final endpoint corrections are both two.
The correction at the removed intermediate vertex cancels between the
incoming comparison and the comparison with the stationary final edge.
-/
private theorem segment_join_of_comparisons (first middle last : Gaussian.Basic.Canonical)
    (incoming : Comparison.SegmentHomotopyFormula coordinatePolynomial coordinatePolynomial first middle first last)
    (connector : Comparison.SegmentHomotopyFormula coordinatePolynomial coordinatePolynomial middle last last last) :
    (Segment.segment coordinatePolynomial first last).doubledWinding =
      (Segment.segment coordinatePolynomial first middle).doubledWinding +
        (Segment.segment coordinatePolynomial middle last).doubledWinding := by
  have before := Comparison.segmentRaw_eq_of_homotopy incoming
  have after := Comparison.segmentRaw_eq_of_homotopy connector
  rewrite [coordinate_segment_self_doubledWinding,
    Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2_self] at after
  rewrite [Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2_self] at before
  have arithmetic (left right joined correction : Int)
      (incoming : joined = left + 2 - correction) (outgoing : 0 = right + correction - 2) :
      joined = left + right := by
    have balance : right + correction = 2 := by
      calc
        right + correction = (right + correction - 2) + 2 := by ring1
        _ = 0 + 2 := congrArg (fun value : Int => value + 2) outgoing.symm
        _ = 2 := rfl
    exact incoming.trans ((congrArg (fun value : Int => left + value - correction) balance.symm).trans (by ring1))
  exact arithmetic _ _ _ _ before after

/-- Removing a close intermediate vertex preserves the sum of its two nonvanishing coordinate indices.

Both original whole segments have the same positive quadrance floor.
The intermediate-to-final squared gap is at most half that floor, so each
synchronized comparison retains a positive half-floor dominance margin.
-/
theorem segment_join_of_close (first middle last : Gaussian.Basic.Canonical)
    (lower : Fraction.Rational) (positive : 0 < lower)
    (incoming : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      lower ≤ Gaussian.Norm.Basic.normSq (Affine.line first (middle - first) time))
    (connector : ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
      lower ≤ Gaussian.Norm.Basic.normSq (Affine.line middle (last - middle) time))
    (close : Gaussian.Norm.Basic.normSq (middle - last) ≤ lower / 2) :
    (Segment.segment coordinatePolynomial first last).doubledWinding =
      (Segment.segment coordinatePolynomial first middle).doubledWinding +
        (Segment.segment coordinatePolynomial middle last).doubledWinding := by
  have margin {source target : Gaussian.Basic.Canonical}
      (sourceLower : lower ≤ Gaussian.Norm.Basic.normSq source)
      (error : Gaussian.Norm.Basic.normSq (source - target) ≤ lower / 2) :
      lower / 2 ≤ Gaussian.Norm.Basic.normSq source - Gaussian.Norm.Basic.normSq (source - target) :=
    (calc
      lower / 2 = (lower / 2) * 2 - lower / 2 := by ring1
      _ = lower - lower / 2 := congrArg (fun value : Fraction.Rational => value - lower / 2)
        (Fraction.Field.div_mul_cancel_of_ne lower 2 (by decide))).trans_le
      (Fraction.Order.Arithmetic.sub_le_sub_direct sourceLower error)
  have halfPositive : 0 < lower / 2 := Fraction.Order.Field.div_pos_direct positive (by decide)
  apply segment_join_of_comparisons
  · apply Comparison.SegmentHomotopyFormula.of_normDominance coordinatePolynomial coordinatePolynomial
      first middle first last (lower / 2) halfPositive
    intro time unit
    simpa only [-eq_self, -iff_self, coordinatePolynomial_eval] using
      margin (incoming time unit)
        ((Affine.Segment.normSq_line_sub_line_same_source_le first middle last unit).trans close)
  · apply Comparison.SegmentHomotopyFormula.of_normDominance coordinatePolynomial coordinatePolynomial
      middle last last last (lower / 2) halfPositive
    intro time unit
    simpa only [-eq_self, -iff_self, coordinatePolynomial_eval, Affine.Segment.line_self] using
      margin (connector time unit) ((Affine.Segment.normSq_line_sub_target_le middle last unit).trans close)

end Purelib.Polynomial.Winding.Polygon.Coordinate
