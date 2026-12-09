module

public import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.RootIsolation.State.WindingOne.Basic

public import Purelib.Geometry.Rational.Box.Bounds
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

/-!
# Shrinking winding-one tracks and their original nominal views

The polynomial and ambient box index the retained initial winding-one state and refinement operation. Each positive
accuracy request carries nestedness, strict interior and squared-diagonal bounds.
-/

public section

namespace Purelib.RootIsolation.Track.Basic

/-- A total finite shrinking track, with strict nesting available in addition
to ordinary nesting and the displayed squared-diagonal request.

The polynomial and ambient box index the retained initial winding-one state and refinement operation. Each positive
accuracy request carries nestedness, strict interior and squared-diagonal bounds. -/
structure WindingOneTrack (p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) (ambient :
  Box) where
  /-- The retained initial winding-one state. -/ initial : State.WindingOne.Basic.WindingOneState p ambient
  /-- Refine any supplied winding-one state to a positive rational accuracy request. -/ refine : (current :
    State.WindingOne.Basic.WindingOneState p ambient) →
    (epsilon : Fraction.Rational) → 0 < epsilon → State.WindingOne.Basic.WindingOneState p ambient
  /-- The refined box lies within the exact preceding box. -/ nested : ∀ current epsilon positive,
    (refine current epsilon positive).box.Refines current.box
  /-- The refined box lies strictly inside the exact preceding box. -/ strict : ∀ current epsilon positive,
    (refine current epsilon positive).box.StrictInterior current.box
  /-- The refined box's squared diagonal is at most the squared requested accuracy. -/ accurate : ∀ current epsilon
    positive,
    (refine current epsilon positive).box.diagonalSq ≤ epsilon ^ 2

constructive_injectivity WindingOneTrack

namespace WindingOneTrack

open Bounds.AccuracyRadius
open Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {p : CoefficientPolynomial} {ambient : Box} (track : WindingOneTrack p ambient)
    (current : State.WindingOne.Basic.WindingOneState p ambient) (target : Fraction.Rational) (positive : 0 < target)

/-- Refine the original winding state to a strict squared-diagonal target using a rational radius. -/
@[expose] def refineSquared : State.WindingOne.Basic.WindingOneState p ambient :=
  track.refine current (accuracyRadius target) (accuracyRadius_pos positive)

/-- The box returned for a squared target refines the original input box. -/
theorem refineSquared_nested : (track.refineSquared current target positive).box.Refines current.box :=
  track.nested current _ _

/-- The box returned for a squared target lies strictly inside the original input box. -/
theorem refineSquared_strict : (track.refineSquared current target positive).box.StrictInterior current.box :=
  track.strict current _ _

/-- The refined box's squared diagonal is strictly below the requested target. -/
theorem refineSquared_accurate : (track.refineSquared current target positive).box.diagonalSq < target :=
  (track.accurate current _ _).trans_lt (accuracyRadius_sq_lt positive)

end WindingOneTrack

end Purelib.RootIsolation.Track.Basic

end
