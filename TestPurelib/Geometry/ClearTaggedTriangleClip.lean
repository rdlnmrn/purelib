module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Stability
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Tactic.Ring

/-! Exact signed clipping away from the edges of the original unit-square triangles. -/

namespace TestPurelib.Geometry.ClearTaggedTriangleClip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Triangles.Crossing.Chain (point reading)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- This physical box stays strictly below the original unit-square diagonal. -/
private def box : Box := ⟨1 / 2, 3 / 4, 1 / 8, 1 / 4, by decide, by decide⟩

/-- The target cell's closed lower-left tag is retained as its actual query. -/
private def tag : Tagged box :=
  ⟨⟨1 / 2, 1 / 8⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

/-- The original positive source face below the unit-square diagonal. -/
private def lower := lowerTriangle Box.unit

/-- The actual reversed ordering of the same lower source corners. -/
private def reversed : CoordinateTriangle := ⟨lower.first, lower.third, lower.second⟩

/-- The original positive source face above the unit-square diagonal. -/
private def upper := upperTriangle Box.unit

/-- A bounded segment between endpoints sharing a real coordinate stays on that coordinate. -/
private theorem avoids_vertical (a b : Point Rational) (q : Canonical) (x : Rational)
    (first : a.x = x) (last : b.x = x) (different : q.re ≠ x) :
    ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧ Affine.affineCombination (1 - t) a t b = point q := by
  rintro ⟨t, _, _, reading⟩
  have real := congrArg Point.x reading
  change (1 - t) * a.x + t * b.x = q.re at real
  rw [first, last] at real
  exact different (real.symm.trans (by ring1))

/-- A bounded segment between endpoints sharing an imaginary coordinate stays on that coordinate. -/
private theorem avoids_horizontal (a b : Point Rational) (q : Canonical) (y : Rational)
    (first : a.y = y) (last : b.y = y) (different : q.im ≠ y) :
    ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧ Affine.affineCombination (1 - t) a t b = point q := by
  rintro ⟨t, _, _, reading⟩
  have imag := congrArg Point.y reading
  change (1 - t) * a.y + t * b.y = q.im at imag
  rw [first, last] at imag
  exact different (imag.symm.trans (by ring1))

/-- The original two diagonal endpoints preserve equal coordinates along their segment. -/
private theorem avoids_diagonal (a b : Point Rational) (q : Canonical)
    (first : a.x = a.y) (last : b.x = b.y) (different : q.re ≠ q.im) :
    ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧ Affine.affineCombination (1 - t) a t b = point q := by
  rintro ⟨t, _, _, reading⟩
  have real := congrArg Point.x reading
  have imag := congrArg Point.y reading
  change (1 - t) * a.x + t * b.x = q.re at real
  change (1 - t) * a.y + t * b.y = q.im at imag
  rw [first, last] at real
  exact different (real.symm.trans imag)

/-- The actual target is strictly below the diagonal. -/
private theorem below (q : Canonical) (inside : box.Contains q) : q.im < q.re :=
  inside.2.2.2.trans_lt ((show (1 / 4 : Rational) < 1 / 2 by decide).trans_le inside.1)

/-- The original three lower-face segments all miss the closed target box. -/
private theorem lowerClear : EdgeClear box lower := by
  intro q inside
  exact ⟨avoids_horizontal _ _ q 0 rfl rfl
      (((show (0 : Rational) < 1 / 8 by decide).trans_le inside.2.2.1).ne'),
    avoids_vertical _ _ q 1 rfl rfl (inside.2.1.trans_lt (by decide : (3 / 4 : Rational) < 1)).ne,
    avoids_diagonal _ _ q rfl rfl (below q inside).ne'⟩

/-- The reversed face keeps the same three geometric segments in its opposite order. -/
private theorem reversedClear : EdgeClear box reversed := by
  intro q inside
  exact ⟨avoids_diagonal _ _ q rfl rfl (below q inside).ne',
    avoids_vertical _ _ q 1 rfl rfl (inside.2.1.trans_lt (by decide : (3 / 4 : Rational) < 1)).ne,
    avoids_horizontal _ _ q 0 rfl rfl
      (((show (0 : Rational) < 1 / 8 by decide).trans_le inside.2.2.1).ne')⟩

/-- The original three upper-face segments also miss this closed target box. -/
private theorem upperClear : EdgeClear box upper := by
  intro q inside
  exact ⟨avoids_diagonal _ _ q rfl rfl (below q inside).ne',
    avoids_horizontal _ _ q 1 rfl rfl (inside.2.2.2.trans_lt (by decide : (1 / 4 : Rational) < 1)).ne,
    avoids_vertical _ _ q 0 rfl rfl
      (((show (0 : Rational) < 1 / 2 by decide).trans_le inside.1).ne')⟩

/-- The exact positive clip has the full original target content. -/
theorem lower_weight : cellArea box lower = 1 / 32 := by
  have result := cellArea_eq_tagCrossing_of_edgeClear ⟨by decide, by decide⟩ tag lower lowerClear
  exact result.trans (by decide +kernel)

/-- Reversing the original face gives the negative full content at the same tag. -/
theorem reversed_weight : cellArea box reversed = -(1 / 32) := by
  have result := cellArea_eq_tagCrossing_of_edgeClear ⟨by decide, by decide⟩ tag reversed reversedClear
  exact result.trans (by decide +kernel)

/-- The untouched upper source face contributes no overlap weight. -/
theorem upper_weight : cellArea box upper = 0 := by
  have result := cellArea_eq_tagCrossing_of_edgeClear ⟨by decide, by decide⟩ tag upper upperClear
  exact result.trans (by decide +kernel)

/-- One actual physical sample with the retained box, tag and exact content. -/
private def sample : Mesh.Sample (fun _ => 0) :=
  ⟨box, tag, Box.Content.boxContent box, rfl, 0, rfl⟩

/-- Cache all three exact source clips at the same original physical tag. -/
private def bank : Overlaps [lower, reversed, upper] [sample] (fun face => [face]) Mesh.Sample.box :=
  Overlaps.build [lower, reversed, upper] [sample] (fun face => [face]) Mesh.Sample.box

/-- The actual original overlap entries keep the positive, reversed and zero clip readbacks. -/
theorem exact_weights :
    bank.weight 0 0 = 1 / 32 ∧ bank.weight 1 0 = -(1 / 32) ∧ bank.weight 2 0 = 0 :=
  ⟨(bank.weight_singleton 0 0 lower rfl).trans lower_weight,
    (bank.weight_singleton 1 0 reversed rfl).trans reversed_weight,
    (bank.weight_singleton 2 0 upper rfl).trans upper_weight⟩

end TestPurelib.Geometry.ClearTaggedTriangleClip
