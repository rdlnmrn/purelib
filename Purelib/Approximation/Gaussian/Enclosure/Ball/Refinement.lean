module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Approximation.Gaussian.Enclosure.Ball.Basic

open Purelib

open Purelib.Approximation.Gaussian.Enclosure

section
@[expose] public section

/-!
# Finite enclosure representations and direct translations

This module instantiates the generic protocol for rational balls, rational
boxes, boxed raw CCL prefixes, finite fast-Cauchy indices, and states of an
arbitrary progressive enclosure process.
-/

namespace Purelib.Approximation.Gaussian.Enclosure.Ball.Refinement
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic.Canonical

section Ball

/-- Pointwise refinement is the honest order on isolated balls: every reading of the inner ball is also a reading of the
outer ball. -/
def Refines (inner outer :
  Ball) : Prop :=
  ∀ {value : Data.Gaussian.Basic.Canonical}, inner.Contains value → outer.Contains value

/-- Every isolated rational ball refines itself. -/
theorem refines_refl (ball :
  Ball) : Refines ball ball :=
  fun inside => inside

/-- Compose two pointwise refinements of isolated rational balls. -/
theorem refines_trans {inner middle outer :
  Ball}
    (innerMiddle : Refines inner middle)
    (middleOuter : Refines middle outer) :
      Refines inner outer :=
  fun inside => middleOuter (innerMiddle inside)
/-- A checked squared-distance budget proves refinement of two original rational balls.

Every inner reading is bounded through the same retained inner center.
Twice the inner squared radius plus center displacement pays the actual
outer radius; no sampled membership is used as a whole-ball premise. -/
theorem refines_of_bound (inner outer : Ball)
    (budget : 2 * (inner.radiusSq + Norm.Basic.normSq (inner.center - outer.center)) ≤ outer.radiusSq) :
    Refines inner outer := by
  intro value inside
  have shifted := Arithmetic.add_le_add_right_direct inside (Norm.Basic.normSq (inner.center - outer.center))
  exact (Norm.Bounds.normSq_sub_le_via value inner.center outer.center).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct shifted (by decide)).trans budget)

end Ball
end Purelib.Approximation.Gaussian.Enclosure.Ball.Refinement

end
