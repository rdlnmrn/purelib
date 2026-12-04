module

public import Purelib.Curves.Legendre.Paths.AxisSegment
public import Purelib.Curves.Legendre.Paths.AxisSegment.Window
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Oriented midpoint subdivision of an original axis segment

Both restrictions use the original affine parametrization and keep its
original outer indices. The safety owners compute their own clearances
from the original whole-axis avoidance.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction

variable {start finish : Canonical} (segment : AxisSegment start finish)

/-- The first original midpoint restriction, with the original starting index. -/
@[expose] def firstHalf : AxisSegment start (segment.pointAt (1 / 2)) :=
  (segment.restrict 0 (1 / 2)).castParameters segment.pointAt_zero rfl

/-- The second original midpoint restriction, with the original ending index. -/
@[expose] def secondHalf : AxisSegment (segment.pointAt (1 / 2)) finish :=
  (segment.restrict (1 / 2) 1).castParameters rfl segment.pointAt_one

/-- The first child reads the original axis at half of its supplied parameter. -/
theorem firstHalf_pointAt (parameter : Rational) :
    segment.firstHalf.pointAt parameter = segment.pointAt (parameter * (1 / 2)) := by
  unfold firstHalf
  rewrite [castParameters_pointAt, restrict_pointAt]
  exact congrArg segment.pointAt (by ring1)

/-- The second child reads the original axis from its midpoint at half of its supplied parameter. -/
theorem secondHalf_pointAt (parameter : Rational) :
    segment.secondHalf.pointAt parameter = segment.pointAt (1 / 2 + parameter * (1 / 2)) := by
  unfold secondHalf
  rewrite [castParameters_pointAt, restrict_pointAt]
  apply congrArg segment.pointAt
  rw [show (1 : Rational) - 1 / 2 = 1 / 2 by decide +kernel]

namespace Safe

variable {segment} (safe : AxisSegment.Safe segment)

/-- The first midpoint restriction computes safety from the original avoidance on that restriction. -/
@[expose] def firstHalf : AxisSegment.Safe segment.firstHalf :=
  let preserves {excluded : Canonical} (avoids : segment.Avoids excluded) : segment.firstHalf.Avoids excluded :=
    fun parameter lower upper hits =>
      let restricted := avoids.restrict 0 (1 / 2) (by decide +kernel) (by decide +kernel)
      let readback := (segment.restrict 0 (1 / 2)).castParameters_pointAt segment.pointAt_zero rfl parameter
      restricted parameter lower upper (readback.symm.trans hits)
  Safe.ofAvoidance segment.firstHalf (preserves safe.avoidsZero.avoids) (preserves safe.avoidsOne.avoids)

/-- The second midpoint restriction computes safety from the original avoidance on that restriction. -/
@[expose] def secondHalf : AxisSegment.Safe segment.secondHalf :=
  let preserves {excluded : Canonical} (avoids : segment.Avoids excluded) : segment.secondHalf.Avoids excluded :=
    fun parameter lower upper hits =>
      let restricted := avoids.restrict (1 / 2) 1 (by decide +kernel) (by decide +kernel)
      let readback := (segment.restrict (1 / 2) 1).castParameters_pointAt rfl segment.pointAt_one parameter
      restricted parameter lower upper (readback.symm.trans hits)
  Safe.ofAvoidance segment.secondHalf (preserves safe.avoidsZero.avoids) (preserves safe.avoidsOne.avoids)

end Safe

/-- The first original child has half the parent displacement, including zero and reversed displacement. -/
theorem firstHalf_direction :
    segment.pointAt (1 / 2) - start = scale (1 / 2) (finish - start) := by
  rewrite [segment.pointAt_eq_scale]
  ring1

/-- The second original child has the same half displacement as the first. -/
theorem secondHalf_direction :
    finish - segment.pointAt (1 / 2) = scale (1 / 2) (finish - start) := by
  rewrite [segment.pointAt_eq_scale]
  have half (first last : Rational) : last - (first + 1 / 2 * (last - first)) = 1 / 2 * (last - first) :=
    (show last - (first + 1 / 2 * (last - first)) = (1 - 1 / 2) * (last - first) by ring1).trans
      (congrArg (fun ratio : Rational => ratio * (last - first)) (by decide +kernel))
  apply Basic.ext
  · simp only [Basic.sub_re, Basic.add_re, Scale.scale_re]
    exact half _ _
  · simp only [Basic.sub_im, Basic.add_im, Scale.scale_im]
    exact half _ _

end Purelib.Curves.Legendre.Paths.AxisSegment

end
