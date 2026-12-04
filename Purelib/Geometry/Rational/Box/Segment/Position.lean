module

public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Rat.Interval.ConvexCombination
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Tactic.Ring

/-! # Segment positions inside closed rational boxes -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- A closed projected enclosure containing both edge endpoints contains every bounded point of the actual edge. -/
public theorem contains_segment {box : Box} {query first last : Canonical} (initial : box.Contains first)
    (terminal : box.Contains last) (position : DiagonalCrossing.SegmentPosition query first last) :
    box.Contains query := by
  have horizontal := coordinate_between ⟨initial.1, initial.2.1⟩ ⟨terminal.1, terminal.2.1⟩
    ⟨position.lower, position.upper⟩
  have vertical := coordinate_between initial.2.2 terminal.2.2 ⟨position.lower, position.upper⟩
  have x := congrArg Point.x position.reading
  have y := congrArg Point.y position.reading
  change (1 - position.time) * first.re + position.time * last.re = query.re at x
  change (1 - position.time) * first.im + position.time * last.im = query.im at y
  have horizontalRead : first.re + position.time * (last.re - first.re) = query.re :=
    (show _ = (1 - position.time) * first.re + position.time * last.re by ring1).trans x
  have verticalRead : first.im + position.time * (last.im - first.im) = query.im :=
    (show _ = (1 - position.time) * first.im + position.time * last.im by ring1).trans y
  rw [horizontalRead] at horizontal
  rw [verticalRead] at vertical
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

/-- Strict separation of an original edge enclosure excludes the complete closed target rectangle.

The premise checks only the enclosure endpoints and the strict coordinate
gap. The original edge parameter and its finite affine reading provide
the pointwise exclusion needed by signed planar clipping.
-/
public theorem Separated.excludes_segment {box target : Box} {query first last : Canonical}
    (separate : box.Separated target) (initial : box.Contains first) (terminal : box.Contains last)
    (position : DiagonalCrossing.SegmentPosition query first last) : ¬ target.Contains query := by
  have inSource := contains_segment initial terminal position
  intro inTarget
  rcases separate with left | right | below | above
  · exact (inTarget.1.trans_lt (left.trans_le' inSource.2.1)).false
  · exact (inSource.1.trans_lt (right.trans_le' inTarget.2.1)).false
  · exact (inTarget.2.2.1.trans_lt (below.trans_le' inSource.2.2.2)).false
  · exact (inSource.2.2.1.trans_lt (above.trans_le' inTarget.2.2.2)).false

end Purelib.Geometry.Rational.Box
