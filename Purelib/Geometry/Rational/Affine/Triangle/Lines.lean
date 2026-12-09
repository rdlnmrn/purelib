module

public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Directed readings on one rational affine line

Three points of the same rational supporting line have zero determinant.
A positive affine fibre from that line to a point of positive directed
reading misses every point on the line, for every positive coefficient.
No unit bounds or separate nonstationarity certificate are required.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Three rational parameters on one original affine line have zero determinant. -/
theorem determinant_on_line (first last : Canonical) (source target query : Fraction.Rational) :
    determinant (line first (last - first) source)
      (line first (last - first) target) (line first (last - first) query) = 0 := by
  simp only [-eq_self, -iff_self, determinant, line,
    Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im,
    Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- A positive fibre from the same supporting line misses all of that line.

The determinant is measured on any positively oriented nondegenerate
subsegment. No bounds on the three line parameters or upper bound on the
positive fibre coefficient are needed.
-/
theorem positive_fibre_ne_line (first last outer : Canonical)
    (source target origin query fibre : Fraction.Rational)
    (side : 0 < determinant (line first (last - first) source)
      (line first (last - first) target) outer) (fibrePositive : 0 < fibre) :
    line (line first (last - first) origin)
        (outer - line first (last - first) origin) fibre ≠
      line first (last - first) query := by
  let a := line first (last - first) source
  let b := line first (last - first) target
  let startPoint := line first (last - first) origin
  have sourceZero : determinant a b startPoint = 0 := determinant_on_line first last source target origin
  have targetZero : determinant a b (line first (last - first) query) = 0 :=
    determinant_on_line first last source target query
  have reading : determinant a b (line startPoint (outer - startPoint) fibre) =
      fibre * determinant a b outer :=
    (determinant_line a b startPoint outer fibre).trans (by rewrite [sourceZero]; ring1)
  have positive := (Arithmetic.mul_pos_direct fibrePositive side).trans_eq reading.symm
  intro meeting
  exact positive.ne' ((congrArg (determinant a b) meeting).trans targetZero)

/-- A strict positive source segment misses an entire weak negative target segment in the same determinant frame. -/
theorem strict_fibre_ne_segment (first second sourceInner sourceOuter targetFirst targetLast : Canonical)
    {sourceTime targetTime : Fraction.Rational}
    (sourceInnerPositive : 0 < determinant first second sourceInner)
    (sourceOuterPositive : 0 < determinant first second sourceOuter)
    (targetFirstNonpositive : determinant first second targetFirst ≤ 0)
    (targetLastNonpositive : determinant first second targetLast ≤ 0)
    (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (targetUnit : 0 ≤ targetTime ∧ targetTime ≤ 1) :
    line sourceInner (sourceOuter - sourceInner) sourceTime ≠
      line targetFirst (targetLast - targetFirst) targetTime := by
  let sourceFirst := determinant first second sourceInner
  let sourceLast := determinant first second sourceOuter
  let targetStart := determinant first second targetFirst
  let targetFinish := determinant first second targetLast
  have sourceBounds := Box.coordinate_between
    (show min sourceFirst sourceLast ≤ sourceFirst ∧ sourceFirst ≤ max sourceFirst sourceLast from
      ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩)
    (show min sourceFirst sourceLast ≤ sourceLast ∧ sourceLast ≤ max sourceFirst sourceLast from
      ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩) sourceUnit
  have targetBounds := Box.coordinate_between
    (show min targetStart targetFinish ≤ targetStart ∧ targetStart ≤ max targetStart targetFinish from
      ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩)
    (show min targetStart targetFinish ≤ targetFinish ∧ targetFinish ≤ max targetStart targetFinish from
      ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩) targetUnit
  have sourcePositive : 0 < determinant first second
      (line sourceInner (sourceOuter - sourceInner) sourceTime) :=
    (Basic.lt_min sourceInnerPositive sourceOuterPositive).trans_le
      (sourceBounds.1.trans_eq (determinant_line first second sourceInner sourceOuter sourceTime).symm)
  have targetNonpositive : determinant first second
      (line targetFirst (targetLast - targetFirst) targetTime) ≤ 0 :=
    (determinant_line first second targetFirst targetLast targetTime).trans_le
      (targetBounds.2.trans (Basic.max_le targetFirstNonpositive targetLastNonpositive))
  intro meeting
  exact (sourcePositive.trans_eq (congrArg (determinant first second) meeting)).2 targetNonpositive

/-- Reversing the last two entries makes a positive determinant nonpositive. -/
theorem determinant_swap_last_nonpositive (first second third : Canonical)
    (positive : 0 < determinant first second third) : determinant first third second ≤ 0 := by
  have reading : determinant first third second = -determinant first second third := by
    unfold determinant
    ring1
  exact reading.trans_le
    ((Arithmetic.neg_le_neg_direct positive.le).trans_eq (show -(0 : Fraction.Rational) = 0 by ring1))

/-- The determinant on a remaining affine subsegment is its remaining coefficient times the full reading. -/
theorem determinant_remaining_segment (first last query : Canonical) (time : Fraction.Rational) :
    determinant (line first (last - first) time) last query = (1 - time) * determinant first last query := by
  simp only [-eq_self, -iff_self, determinant, line, Basic.sub_re, Basic.sub_im,
    Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
  ring1

/-- Reversing the directed endpoints negates the same original determinant reading. -/
theorem determinant_reverse (first last query : Canonical) :
    determinant last first query = -determinant first last query := by
  unfold determinant
  ring1

end Purelib.Geometry.Rational.Affine.Triangle
