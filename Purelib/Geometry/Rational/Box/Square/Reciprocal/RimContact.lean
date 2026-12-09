module

public import Purelib.Geometry.Rational.Box.Square.Reciprocal
public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Directed side clocks at a shared exterior ray -/

namespace Purelib.Geometry.Rational.Box.Square

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale scale_re scale_im)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Geometry.Rational.Polygon.Boundary (Contact)
open Purelib.Geometry.Rational.Affine (line line_injective line_zero line_one)

/-- Each bounded side is one of the four original square occurrences. -/
private theorem square_sides (side : Fin 4) : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by
  by_cases zero : side.val = 0
  · exact .inl (Fin.ext zero)
  by_cases one : side.val = 1
  · exact .inr (.inl (Fin.ext one))
  by_cases two : side.val = 2
  · exact .inr (.inr (.inl (Fin.ext two)))
  have bound := side.isLt
  exact .inr (.inr (.inr (Fin.ext (by omega0))))

/-- The second factor cannot exceed the first when the first hit is on the square and the second is inside. -/
private theorem radial_le {radius first last : Rational} (positive : 0 < radius)
    (firstPositive : 0 < first) (point : Canonical)
    (boundary : Box.Boundary.OnBoxBoundary (Box.symmetric radius positive.le) (scale first point))
    (inside : (Box.symmetric radius positive.le).Contains (scale last point)) : last ≤ first := by
  have pay (coordinate : Rational) (saturated : first * coordinate = radius)
      (covered : last * coordinate ≤ radius) : last ≤ first := by
    have coordinatePositive := Arithmetic.pos_of_mul_pos_right_direct
      (saturated.symm ▸ positive) firstPositive.le
    exact Arithmetic.le_of_mul_le_mul_right_direct (covered.trans_eq saturated.symm) coordinatePositive
  have negative (factor coordinate : Rational) : factor * -coordinate = -(factor * coordinate) := by ring1
  rcases boundary.2 with left | right | bottom | top
  · have lower := inside.1
    change -radius ≤ (scale last point).re at lower
    change (scale first point).re = -radius at left
    rw [scale_re] at lower left
    exact pay (-point.re) ((negative first point.re).trans ((congrArg Neg.neg left).trans (by ring1)))
      ((negative last point.re).trans_le
        ((Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)))
  · exact pay point.re ((scale_re _ _).symm.trans right)
      ((scale_re _ _).symm.trans_le inside.2.1)
  · have lower := inside.2.2.1
    change -radius ≤ (scale last point).im at lower
    change (scale first point).im = -radius at bottom
    rw [scale_im] at lower bottom
    exact pay (-point.im) ((negative first point.im).trans ((congrArg Neg.neg bottom).trans (by ring1)))
      ((negative last point.im).trans_le
        ((Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)))
  · exact pay point.im ((scale_im _ _).symm.trans top)
      ((scale_im _ _).symm.trans_le inside.2.2.2)

/-- Two selections of the same exterior ray retain the same radial factor. -/
public theorem ExteriorSelection.radial_eq {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (first last : ExteriorSelection radius point) :
    first.2.val.1 = last.2.val.1 := by
  have firstBoundary := edgePoint_onBoundary positive.le first.1
    ⟨first.2.property.2.2.1, first.2.property.2.2.2.1⟩
  have lastBoundary := edgePoint_onBoundary positive.le last.1
    ⟨last.2.property.2.2.1, last.2.property.2.2.2.1⟩
  rw [first.2.property.2.2.2.2] at firstBoundary
  rw [last.2.property.2.2.2.2] at lastBoundary
  exact Basic.le_antisymm _ _
    (radial_le positive last.2.property.1 point lastBoundary firstBoundary.1)
    (radial_le positive first.2.property.1 point firstBoundary lastBoundary.1)

/-- Two selections of the same exterior ray retain the same projected point.

The comparison uses both original retained scales and their exact square
boundary readbacks. At a corner either incident side can represent that
same point.
-/
public theorem ExteriorSelection.point_eq {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (first last : ExteriorSelection radius point) :
    edgePoint radius first.1 first.2.val.2 = edgePoint radius last.1 last.2.val.2 :=
  first.2.property.2.2.2.2.trans
    ((congrArg (fun factor => scale factor point) (first.radial_eq positive last)).trans
      last.2.property.2.2.2.2.symm)

/-- Distinct affine ends make the displayed segment clock injective. -/
private theorem segment_injective {first last : Canonical} (different : last ≠ first) :
    Function.Injective (line first (last - first)) :=
  line_injective _ _ (fun zero => different (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero))

/-- At a common corner, the incoming clock is one and the outgoing clock is zero. -/
private theorem corner_clocks {first middle last : Canonical} {left right : Rational}
    (incoming : middle ≠ first) (outgoing : last ≠ middle)
    (same : line first (middle - first) left = line middle (last - middle) right)
    (cornerRead : line first (middle - first) left = middle) : left = 1 ∧ right = 0 :=
  ⟨segment_injective incoming (cornerRead.trans (line_one _ _).symm),
    segment_injective outgoing (same.symm.trans (cornerRead.trans (line_zero _ _).symm))⟩

/-- A horizontal incoming side and vertical outgoing side can meet only at the common corner. -/
private theorem horizontal_vertical {first middle last : Canonical} {left right : Rational}
    (horizontal : first.im = middle.im) (vertical : middle.re = last.re)
    (incoming : middle.re ≠ first.re) (outgoing : last.im ≠ middle.im)
    (same : line first (middle - first) left = line middle (last - middle) right) : left = 1 ∧ right = 0 :=
  corner_clocks (fun equal => incoming (congrArg Canonical.re equal))
    (fun equal => outgoing (congrArg Canonical.im equal)) same
    (Gaussian.Basic.ext
      ((congrArg Canonical.re same).trans (Affine.Segment.line_re_of_eq _ _ vertical _))
      ((Affine.Segment.line_im_of_eq _ _ horizontal _).trans horizontal))

/-- A vertical incoming side and horizontal outgoing side can meet only at the common corner. -/
private theorem vertical_horizontal {first middle last : Canonical} {left right : Rational}
    (vertical : first.re = middle.re) (horizontal : middle.im = last.im)
    (incoming : middle.im ≠ first.im) (outgoing : last.re ≠ middle.re)
    (same : line first (middle - first) left = line middle (last - middle) right) : left = 1 ∧ right = 0 :=
  corner_clocks (fun equal => incoming (congrArg Canonical.im equal))
    (fun equal => outgoing (congrArg Canonical.re equal)) same
    (Gaussian.Basic.ext ((Affine.Segment.line_re_of_eq _ _ vertical _).trans vertical)
      ((congrArg Canonical.im same).trans (Affine.Segment.line_im_of_eq _ _ horizontal _)))

/-- The actual square side clock is injective at positive radius. -/
private theorem edge_clock_injective {radius : Rational} (positive : 0 < radius) (side : Fin 4) :
    Function.Injective (edgePoint radius side) := by
  have different : -radius ≠ radius := ((Arithmetic.neg_lt_neg_direct positive).trans positive).ne
  rcases square_sides side with rfl | rfl | rfl | rfl
  · exact segment_injective (fun equal => different (congrArg Canonical.re equal).symm)
  · exact segment_injective (fun equal => different (congrArg Canonical.im equal).symm)
  · exact segment_injective (fun equal => different (congrArg Canonical.re equal))
  · exact segment_injective (fun equal => different (congrArg Canonical.im equal))

/-- A directed meeting on two original successive square sides uses clocks one and zero. -/
private theorem successor_clocks {radius : Rational} (positive : 0 < radius) (side : Fin 4)
    {left right : Rational}
    (same : edgePoint radius side left = edgePoint radius (cyclicSuccessor (by decide) side) right) :
    left = 1 ∧ right = 0 := by
  have different : -radius ≠ radius := ((Arithmetic.neg_lt_neg_direct positive).trans positive).ne
  rcases square_sides side with rfl | rfl | rfl | rfl
  · exact horizontal_vertical (first := corner radius 0) (middle := corner radius 1) (last := corner radius 2)
      rfl rfl different.symm different.symm same
  · exact vertical_horizontal (first := corner radius 1) (middle := corner radius 2) (last := corner radius 3)
      rfl rfl different.symm different same
  · exact horizontal_vertical (first := corner radius 2) (middle := corner radius 3) (last := corner radius 0)
      rfl rfl different different same
  · exact vertical_horizontal (first := corner radius 3) (middle := corner radius 0) (last := corner radius 1)
      rfl rfl different different.symm same

/-- The same selected original side of an exterior ray has one retained edge clock. -/
public theorem ExteriorSelection.sameSide_parameter {radius : Rational} (positive : 0 < radius)
    {point : Canonical} (first last : ExteriorSelection radius point) (same : first.1 = last.1) :
    first.2.val.2 = last.2.val.2 :=
  edge_clock_injective positive first.1 ((first.point_eq positive last).trans
    (congrArg (fun side => edgePoint radius side last.2.val.2) same).symm)

/-- Successive selections of one exterior ray keep their original finishing and starting clocks. -/
public theorem ExteriorSelection.successor_parameters {radius : Rational} (positive : 0 < radius)
    {point : Canonical} (first last : ExteriorSelection radius point)
    (next : cyclicSuccessor (by decide : 0 < 4) first.1 = last.1) :
    first.2.val.2 = 1 ∧ last.2.val.2 = 0 :=
  successor_clocks positive first.1 ((first.point_eq positive last).trans
    (congrArg (fun side => edgePoint radius side last.2.val.2) next).symm)

/-- The bottom and top sides cannot meet at any affine clocks of the same positive square. -/
private theorem bottom_top_ne {radius : Rational} (positive : 0 < radius) (left right : Rational) :
    edgePoint radius 0 left ≠ edgePoint radius 2 right := by
  intro same
  have lower : (edgePoint radius 0 left).im = -radius :=
    Affine.Segment.line_im_of_eq (corner radius 0) (corner radius 1) rfl left
  have upper : (edgePoint radius 2 right).im = radius :=
    Affine.Segment.line_im_of_eq (corner radius 2) (corner radius 3) rfl right
  exact ((Arithmetic.neg_lt_neg_direct positive).trans positive).ne
    (lower.symm.trans ((congrArg Canonical.im same).trans upper))

/-- The right and left sides cannot meet at any affine clocks of the same positive square. -/
private theorem right_left_ne {radius : Rational} (positive : 0 < radius) (left right : Rational) :
    edgePoint radius 1 left ≠ edgePoint radius 3 right := by
  intro same
  have upper : (edgePoint radius 1 left).re = radius :=
    Affine.Segment.line_re_of_eq (corner radius 1) (corner radius 2) rfl left
  have lower : (edgePoint radius 3 right).re = -radius :=
    Affine.Segment.line_re_of_eq (corner radius 3) (corner radius 0) rfl right
  exact ((Arithmetic.neg_lt_neg_direct positive).trans positive).ne
    (lower.symm.trans ((congrArg Canonical.re same).symm.trans upper))

/-- Distinguish equal, directed neighboring, and opposite original sides of the square. -/
private theorem side_pair_order : ∀ first last : Fin 4,
    first = last ∨ cyclicSuccessor (by decide) first = last ∨ cyclicSuccessor (by decide) last = first ∨
      (first = 0 ∧ last = 2) ∨ (first = 2 ∧ last = 0) ∨ (first = 1 ∧ last = 3) ∨ (first = 3 ∧ last = 1) :=
  by decide

/-- Exact meetings of directed square sides retain their original polygon contact.

A meeting on one side identifies its clock. A meeting across sides
identifies the incident corner and both directed clocks, including the
last-to-first wrap.
-/
public theorem edgePoint_contact {radius : Rational} (positive : 0 < radius) (first last : Fin 4)
    (left right : Rational) (same : edgePoint radius first left = edgePoint radius last right) :
    Contact (by decide : 0 < 4) first last left right := by
  rcases side_pair_order first last with equal | next | previous | opposite | opposite | opposite | opposite
  · subst last
    exact .inl ⟨rfl, edge_clock_injective positive first same⟩
  · subst last
    exact .inr (.inl ⟨rfl, successor_clocks positive first same⟩)
  · subst first
    have clocks := successor_clocks positive last same.symm
    exact .inr (.inr ⟨rfl, clocks.2, clocks.1⟩)
  · rcases opposite with ⟨rfl, rfl⟩
    exact (bottom_top_ne positive _ _ same).elim
  · rcases opposite with ⟨rfl, rfl⟩
    exact (bottom_top_ne positive _ _ same.symm).elim
  · rcases opposite with ⟨rfl, rfl⟩
    exact (right_left_ne positive _ _ same).elim
  · rcases opposite with ⟨rfl, rfl⟩
    exact (right_left_ne positive _ _ same.symm).elim

/-- A shared exact exterior point identifies the same directed side or the original corner clocks. -/
public theorem ExteriorSelection.contact {radius : Rational} (positive : 0 < radius) {point : Canonical}
    (first last : ExteriorSelection radius point) :
    Contact (by decide : 0 < 4) first.1 last.1 first.2.val.2 last.2.val.2 :=
  edgePoint_contact positive _ _ _ _ (first.point_eq positive last)

end Purelib.Geometry.Rational.Box.Square
