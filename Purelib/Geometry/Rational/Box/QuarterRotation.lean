module

public import Purelib.Geometry.Plane.Quadrant
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quarter rotations of rational boxes

Each endpoint of the rotated box comes from the original box. Closed
membership, including boundaries and degenerate boxes, is transported by the
same coordinate quarter rotation of points.
-/

public section

namespace Purelib.Geometry.Rational.Box.QuarterRotation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)

/-- Every quarter index is one of its four displayed values. -/
private theorem quarters : ∀ q : Quadrant, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide

/-- Rotate an original box by the indicated counterclockwise quarter turns.

Negated coordinates reverse their original endpoint order; odd quarters also
exchange the two original coordinate intervals.
-/
@[expose] def rotate (q : Quadrant) (box : Box) : Box :=
  if q.val = 0 then box
  else if q.val = 1 then
    ⟨-box.yUpper, -box.yLower, box.xLower, box.xUpper,
      Arithmetic.neg_le_neg_direct box.y_valid, box.x_valid⟩
  else if q.val = 2 then
    ⟨-box.xUpper, -box.xLower, -box.yUpper, -box.yLower,
      Arithmetic.neg_le_neg_direct box.x_valid, Arithmetic.neg_le_neg_direct box.y_valid⟩
  else
    ⟨box.yLower, box.yUpper, -box.xUpper, -box.xLower,
      box.y_valid, Arithmetic.neg_le_neg_direct box.x_valid⟩

/-- The index of the inverse of the given original quarter rotation. -/
@[expose] def inverse (q : Quadrant) : Quadrant :=
  if q.val = 0 then 0 else if q.val = 1 then 3 else if q.val = 2 then 2 else 1

/-- Undo the indexed rotation of the original box. -/
@[expose] def unrotate (q : Quadrant) (box : Box) : Box := rotate (inverse q) box

/-- The inverse operation recovers every endpoint of the original box. -/
theorem unrotate_rotate (q : Quadrant) (box : Box) : unrotate q (rotate q box) = box := by
  rcases quarters q with rfl | rfl | rfl | rfl <;>
    apply Box.ext <;> first | rfl | (change -(-_) = _; ring1)

/-- Rotating the inverse box recovers every original endpoint. -/
theorem rotate_unrotate (q : Quadrant) (box : Box) : rotate q (unrotate q box) = box := by
  rcases quarters q with rfl | rfl | rfl | rfl <;>
    apply Box.ext <;> first | rfl | (change -(-_) = _; ring1)

/-- Negation exchanges the two sides of a weak comparison. -/
private theorem neg_left (a b : Rational) : -a ≤ b ↔ -b ≤ a := by
  constructor
  · intro h
    have result := Arithmetic.neg_le_neg_direct h
    have double : -(-a) = a := by ring1
    rw [double] at result
    exact result
  · intro h
    have result := Arithmetic.neg_le_neg_direct h
    have double : -(-b) = b := by ring1
    rw [double] at result
    exact result

/-- Moving a negated right side exchanges the comparison sides. -/
private theorem neg_right (a b : Rational) : a ≤ -b ↔ b ≤ -a := by
  constructor
  · intro h
    have result := Arithmetic.neg_le_neg_direct h
    have double : -(-b) = b := by ring1
    rw [double] at result
    exact result
  · intro h
    have result := Arithmetic.neg_le_neg_direct h
    have double : -(-a) = a := by ring1
    rw [double] at result
    exact result

/-- A point is in the rotated box exactly when its inverse-rotated coordinates are in the original box.

The comparisons are closed and include all edges, axes, corners and zero-width
intervals. The point on the right is read from the existing plane rotation.
-/
theorem contains_iff (q : Quadrant) (box : Box) (point : Canonical) :
    (rotate q box).Contains point ↔
      box.Contains ⟨(Quadrant.unrotate q ⟨point.re, point.im⟩).x,
        (Quadrant.unrotate q ⟨point.re, point.im⟩).y⟩ := by
  rcases quarters q with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · change (-box.yUpper ≤ point.re ∧ point.re ≤ -box.yLower ∧
      box.xLower ≤ point.im ∧ point.im ≤ box.xUpper) ↔
      (box.xLower ≤ point.im ∧ point.im ≤ box.xUpper ∧
        box.yLower ≤ -point.re ∧ -point.re ≤ box.yUpper)
    exact ⟨fun h => ⟨h.2.2.1, h.2.2.2, (neg_right _ _).mp h.2.1, (neg_left _ _).mp h.1⟩,
      fun h => ⟨(neg_left _ _).mpr h.2.2.2, (neg_right _ _).mpr h.2.2.1, h.1, h.2.1⟩⟩
  · change (-box.xUpper ≤ point.re ∧ point.re ≤ -box.xLower ∧
      -box.yUpper ≤ point.im ∧ point.im ≤ -box.yLower) ↔
      (box.xLower ≤ -point.re ∧ -point.re ≤ box.xUpper ∧
        box.yLower ≤ -point.im ∧ -point.im ≤ box.yUpper)
    exact ⟨fun h => ⟨(neg_right _ _).mp h.2.1, (neg_left _ _).mp h.1,
        (neg_right _ _).mp h.2.2.2, (neg_left _ _).mp h.2.2.1⟩,
      fun h => ⟨(neg_left _ _).mpr h.2.1, (neg_right _ _).mpr h.1,
        (neg_left _ _).mpr h.2.2.2, (neg_right _ _).mpr h.2.2.1⟩⟩
  · change (box.yLower ≤ point.re ∧ point.re ≤ box.yUpper ∧
      -box.xUpper ≤ point.im ∧ point.im ≤ -box.xLower) ↔
      (box.xLower ≤ -point.im ∧ -point.im ≤ box.xUpper ∧
        box.yLower ≤ point.re ∧ point.re ≤ box.yUpper)
    exact ⟨fun h => ⟨(neg_right _ _).mp h.2.2.2, (neg_left _ _).mp h.2.2.1, h.1, h.2.1⟩,
      fun h => ⟨h.2.2.1, h.2.2.2, (neg_left _ _).mpr h.2.1, (neg_right _ _).mpr h.1⟩⟩

/-- Rotating a point and its original box preserves and reflects closed membership. -/
theorem contains_rotate (q : Quadrant) (box : Box) (point : Point Rational) :
    (rotate q box).Contains ⟨(Quadrant.rotate q point).x, (Quadrant.rotate q point).y⟩ ↔
      box.Contains ⟨point.x, point.y⟩ := by
  have law := contains_iff q box ⟨(Quadrant.rotate q point).x, (Quadrant.rotate q point).y⟩
  change (rotate q box).Contains _ ↔ box.Contains
    ⟨(Quadrant.unrotate q (Quadrant.rotate q point)).x,
      (Quadrant.unrotate q (Quadrant.rotate q point)).y⟩ at law
  rw [Quadrant.unrotate_rotate] at law
  exact law

/-- Even quarter turns preserve the horizontal width and odd turns exchange it with the vertical width. -/
theorem widthX (q : Quadrant) (box : Box) :
    (rotate q box).widthX = if q.val = 0 ∨ q.val = 2 then box.widthX else box.widthY := by
  rcases quarters q with rfl | rfl | rfl | rfl
  · rfl
  · change -box.yLower - -box.yUpper = box.yUpper - box.yLower
    ring1
  · change -box.xLower - -box.xUpper = box.xUpper - box.xLower
    ring1
  · rfl

/-- Even quarter turns preserve the vertical width and odd turns exchange it with the horizontal width. -/
theorem widthY (q : Quadrant) (box : Box) :
    (rotate q box).widthY = if q.val = 0 ∨ q.val = 2 then box.widthY else box.widthX := by
  rcases quarters q with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change -box.yLower - -box.yUpper = box.yUpper - box.yLower
    ring1
  · change -box.xLower - -box.xUpper = box.xUpper - box.xLower
    ring1

/-- Exact rational box content is invariant under every original quarter rotation. -/
theorem content (q : Quadrant) (box : Box) :
    Content.boxContent (rotate q box) = Content.boxContent box := by
  change (rotate q box).widthX * (rotate q box).widthY = box.widthX * box.widthY
  rw [widthX, widthY]
  rcases quarters q with rfl | rfl | rfl | rfl
  · rfl
  · change box.widthY * box.widthX = box.widthX * box.widthY
    ring1
  · rfl
  · change box.widthY * box.widthX = box.widthX * box.widthY
    ring1


/-- Two original closed boxes have a common point exactly when their rotated boxes do.

The forward witness uses the existing plane rotation of the same original
coordinates; the reverse witness uses its inverse. Both boxes and the shared
point are retained, including intersections consisting only of an edge or point.
-/
theorem commonPoint_iff (q : Quadrant) (left right : Box) :
    (∃ point : Canonical, (rotate q left).Contains point ∧ (rotate q right).Contains point) ↔
      ∃ point : Canonical, left.Contains point ∧ right.Contains point := by
  constructor
  · rintro ⟨point, first, second⟩
    exact ⟨⟨(Quadrant.unrotate q ⟨point.re, point.im⟩).x,
      (Quadrant.unrotate q ⟨point.re, point.im⟩).y⟩,
      (contains_iff q left point).mp first, (contains_iff q right point).mp second⟩
  · rintro ⟨point, first, second⟩
    let original : Point Rational := ⟨point.re, point.im⟩
    exact ⟨⟨(Quadrant.rotate q original).x, (Quadrant.rotate q original).y⟩,
      (contains_rotate q left original).mpr first, (contains_rotate q right original).mpr second⟩

/-- Positive nonseparation is preserved and reflected by the same quarter rotation.

An original nonseparation supplies the existing exact overlap point. In the
opposite direction the rotated boxes supply their overlap point, which is
transported back to the original boxes without assuming positive widths.
-/
theorem not_separated_iff (q : Quadrant) (left right : Box) :
    ¬ (rotate q left).Separated (rotate q right) ↔ ¬ left.Separated right := by
  constructor
  · intro notSeparated separated
    have overlap := contains_overlapPoint_of_not_separated notSeparated
    have common := (commonPoint_iff q left right).mp ⟨_, overlap⟩
    rcases common with ⟨point, first, second⟩
    exact separated.points_ne first second rfl
  · intro notSeparated separated
    have overlap := contains_overlapPoint_of_not_separated notSeparated
    have common := (commonPoint_iff q left right).mpr ⟨_, overlap⟩
    rcases common with ⟨point, first, second⟩
    exact separated.points_ne first second rfl

end Purelib.Geometry.Rational.Box.QuarterRotation
