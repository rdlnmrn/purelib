module

public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.RationalFunctions.Multivariate.Basic
public import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Rational one-form evaluation

The original two-entry rational coefficient bank is contracted with an
actual plane point and velocity. Evaluation retains those exact expressions
and does not construct a replacement form or derivative owner.
-/

public section

namespace Purelib.Geometry.Plane.RationalForm

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data renaming Vector → VectorData

/-- Contract the same original rational coefficient bank with the supplied actual point and velocity. -/
@[expose] def value (forms : VectorData (RationalFunction 2) 2) (point velocity : Point Rational) : Rational :=
  velocity.x * (forms.get 0).eval (Point.environment point) +
    velocity.y * (forms.get 1).eval (Point.environment point)

/-- An actual one-form contraction vanishes when both original retained coefficients read zero at its point. -/
theorem value_zero_of_coefficients (forms : VectorData (RationalFunction 2) 2) (point velocity : Point Rational)
    (zero : ∀ direction, (forms.get direction).eval (Point.environment point) = 0) :
    value forms point velocity = 0 := by
  dsimp only [value]
  rewrite [zero 0, zero 1]
  ring1

end Purelib.Geometry.Plane.RationalForm
