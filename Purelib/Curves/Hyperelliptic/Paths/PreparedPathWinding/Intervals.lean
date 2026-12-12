module

public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Geometry.ClearPath

/-! # Exact winding on retained affine parameter intervals

All intervals use the original segment's same substituted coefficient pair.
Finite Cauchy-index additivity retains every interval, and actual restricted
segments have these same winding readings, including stationary intervals.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearSegment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry.ClearPath (GaussianPolynomial ClearSegment)
open Purelib.Polynomial.Geometry.ClearPath.ClearSegment (pointAt_eq_line)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {polynomial : GaussianPolynomial} {ambient : Box} {start finish : Canonical}

/-- Read the original affine polynomial edge on a supplied rational parameter interval. -/
@[expose] def intervalWinding (_segment : ClearSegment polynomial ambient start finish)
    (left right : Rational) : Int :=
  (PolynomialEdge.ofLine polynomial start (finish - start) left right).doubledWinding

/-- Consecutive intervals of the same actual segment add without changing coefficient owners. -/
theorem intervalWinding_add (segment : ClearSegment polynomial ambient start finish)
    (left middle right : Rational) :
    intervalWinding segment left middle + intervalWinding segment middle right =
      intervalWinding segment left right :=
  (Polynomial.Dense.Rational.CauchyIndex.Basic.cauchyIndex2_add _ _ _ _ _).symm

/-- An interval with identical endpoints has zero exact winding. -/
theorem intervalWinding_self (segment : ClearSegment polynomial ambient start finish) (point : Rational) :
    intervalWinding segment point point = 0 :=
  Data.Int.Arithmetic.sub_eq_zero_of_eq rfl

/-- The same restricted clear segment reads its original parameter-interval winding.

The actual starting-point nonzero certificate controls the stationary case;
no assumption that the two geometric endpoints differ is required.
-/
theorem intervalWinding_restrict (segment : ClearSegment polynomial ambient start finish)
    (within : segment.WithinAmbient) (left right : Rational)
    (leftInside : 0 ≤ left ∧ left ≤ 1) (rightInside : 0 ≤ right ∧ right ≤ 1) :
    rawWinding (segment.restrict within left right leftInside rightInside) =
      intervalWinding segment left right := by
  have nonzero := segment.pointAt_eval_ne_zero left leftInside
  rewrite [pointAt_eq_line segment] at nonzero
  have original := Polynomial.Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial start (finish - start)
    left right nonzero
  rewrite [← pointAt_eq_line segment, ← pointAt_eq_line segment] at original
  exact original

/-- The whole unit parameter interval is the winding of the actual original segment. -/
theorem intervalWinding_zero_one (segment : ClearSegment polynomial ambient start finish) :
    intervalWinding segment 0 1 = rawWinding segment := by
  have nonzero := segment.pointAt_eval_ne_zero 0 (of_decide_eq_true rfl)
  rewrite [pointAt_eq_line segment] at nonzero
  have original := Polynomial.Winding.Polygon.Subdivision.segmentRaw_eq_ofLine polynomial start (finish - start)
    0 1 nonzero
  rewrite [← pointAt_eq_line segment, ← pointAt_eq_line segment,
    Polynomial.Geometry.ClearPath.ClearSegment.pointAt_zero,
    Polynomial.Geometry.ClearPath.ClearSegment.pointAt_one] at original
  exact original.symm

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearSegment
