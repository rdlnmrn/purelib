module

public import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Tactic.Ring

/-! Reversal of certified clear segments and paths with their original line data. -/

@[expose] public section

namespace Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial.Geometry
open Purelib.Polynomial.Geometry.ClearPath
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

namespace ClearSegment

/-- Reverse a certified segment without changing its clearance line. -/
def reverse {polynomial : CoefficientPolynomial} {ambient :
  Box}
    {start finish : Canonical}
    (segment : ClearSegment polynomial ambient start finish) :
    ClearSegment polynomial ambient finish start := by
  cases segment with
  | horizontal xStart xFinish y startLower startUpper finishLower finishUpper
      clearance =>
      exact .horizontal xFinish xStart y finishLower finishUpper
        startLower startUpper clearance
  | vertical x yStart yFinish startLower startUpper finishLower finishUpper
      clearance =>
      exact .vertical x yFinish yStart finishLower finishUpper
        startLower startUpper clearance

/-- Reversing a segment retains the certified line-clearance cache. -/
@[simp] theorem reverse_clearanceBound
    {polynomial : CoefficientPolynomial} {ambient :
      Box}
    {start finish : Canonical}
    (segment : ClearSegment polynomial ambient start finish) :
    (reverse segment).clearanceBound = segment.clearanceBound
      := by
  cases segment <;> rfl

/-- Reversal complements the affine segment parameter. -/
theorem reverse_pointAt
    {polynomial : CoefficientPolynomial} {ambient :
      Box}
    {start finish : Canonical}
    (segment : ClearSegment polynomial ambient start finish)
    (parameter : Fraction.Rational) :
    (reverse segment).pointAt parameter = segment.pointAt (1 -
      parameter) := by
  cases segment <;>
    apply Basic.ext <;>
    simp only [ClearSegment.pointAt,
      Scale.scale_re, Scale.scale_im,
      Basic.add_re,
      Basic.add_im,
      Basic.sub_re,
      Basic.sub_im, Components.Basic.point] <;>
    ring1

/-- Reversing the retained clear geometry preserves containment in its original ambient. -/
theorem reverse_withinAmbient {polynomial : CoefficientPolynomial} {ambient :
  Box}
    {start finish : Canonical}
    (segment : ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) :
    (reverse segment).WithinAmbient := by
  cases segment <;> exact within

end ClearSegment

namespace ClearPath

/-- Reverse a finite clear path and all of its segment orientations. -/
def reverse {polynomial : CoefficientPolynomial} {ambient :
  Box} :
    {start finish : Canonical} ->
      ClearPath polynomial ambient start finish ->
      ClearPath polynomial ambient finish start
  | _, _, .nil point => .nil point
  | start, _, .cons head tail =>
      (reverse tail).append
        (.cons (ClearSegment.reverse head)
          (.nil start))

/-- Reversing the retained clear geometry preserves containment in its original ambient. -/
theorem reverse_withinAmbient {polynomial : CoefficientPolynomial} {ambient :
  Box}
    {start finish : Canonical}
    (path : ClearPath polynomial ambient start finish)
    (within : path.WithinAmbient) :
    (reverse path).WithinAmbient := by
  induction within with
  | nil point => exact .nil point
  | cons headWithin tailWithin inductionHypothesis =>
      exact inductionHypothesis.append
        (.cons
          (ClearSegment.reverse_withinAmbient
            _ headWithin)
          (.nil _))

/-- Reversing a clear path preserves its number of segments.

The finite path recursion retains its original segment order and sheet indices. The equality follows from the displayed
head and the corresponding statement for the same retained tail. -/
@[simp] theorem segmentCount_reverse {polynomial : CoefficientPolynomial}
    {ambient : Box} {start finish :
      Canonical}
    (path : ClearPath polynomial ambient start finish) :
    (reverse path).segmentCount =
      path.segmentCount := by
  induction path with
  | nil => rfl
  | @cons start middle finish head tail inductionHypothesis =>
      change ((reverse tail).append
        (.cons (ClearSegment.reverse head)
          (.nil start))).segmentCount = tail.segmentCount + 1
      rewrite [segmentCount_append, inductionHypothesis]
      exact Eq.refl _

end ClearPath

end Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
