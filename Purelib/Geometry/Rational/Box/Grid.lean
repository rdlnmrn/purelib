module

public import Purelib.Geometry.Rational.Box.Dimensions
public import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Rounding.Floor
public import Init.Data.Int.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Exact grid spacing, coordinate rounding, and retained integer grid replay witnesses for rational boxes. -/

@[expose] public section

namespace Purelib.Geometry.Rational.Box.Grid

open Purelib.Data.Rat
open Purelib.Data.Rat.Rounding

/-- The grid spacing uses the smallest of the tolerance and the two box widths, scaled by the refinement factor. -/
def grid (box : Box) (epsilon : Fraction.Rational) (extraBits : Nat) : Fraction.Rational :=
  min epsilon (min box.widthX box.widthY) / (64 * 2 ^ extraBits)

/-- Round a Gaussian point onto a rational grid fine enough for both the request and the current box.

Explicit integer construction avoids a unary cast of a large numerator. -/
def roundedCenter (box : Box) (epsilon : Fraction.Rational) (extraBits : Nat)
    (center : Purelib.Data.Gaussian.Basic.Canonical) : Purelib.Data.Gaussian.Basic.Canonical :=
  let spacing := grid box epsilon extraBits
  let rounded := fun value : Fraction.Rational =>
    Fraction.Cast.fromInt (Floor.floor (value / spacing)) * spacing
  ⟨rounded center.re, rounded center.im⟩

namespace Replay

set_option genInjectivity false in
/-- Integer grid coordinates retained for finite replay.

The record stores the proposed real and imaginary floors; a replay checker supplies the separate arithmetic validation.
-/
structure Witness where
  /-- The retained integer floor for the real coordinate. -/ realFloor : Int
  /-- The retained integer floor for the imaginary coordinate. -/ imaginaryFloor : Int

constructive_injectivity Witness

end Replay

end Purelib.Geometry.Rational.Box.Grid

end
