module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Box.Basic

import Purelib.Data.Rat.Fraction.Field
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry

section
@[expose] public section

/-!
Expose the original candidate's winding request before clearance construction.
The pending value caches its selected band. Supplying a source-certified
winding restores exactly the original complete optional refinement, including
the original clearance constructors. No alternative owner is substituted.
-/

namespace Purelib.Geometry.Rational.Box.Budget.Center

/-- The minimum of one eighth of the requested tolerance and one quarter of the four center-to-side gaps. -/
def radius (box : Rational.Box) (epsilon :
  Fraction.Rational) (center : Data.Gaussian.Basic.Canonical) : Fraction.Rational :=
  min (epsilon / 8) (min (center.re - box.xLower)
    (min (box.xUpper - center.re)
      (min (center.im - box.yLower) (box.yUpper - center.im))) / 4)

end Purelib.Geometry.Rational.Box.Budget.Center

end
