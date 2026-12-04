module

import Purelib.Geometry.Rational.Box.Convex
import Purelib.Geometry.Plane.Point.Affine

/-! Ordinary-import clients of strict rational box interpolation. -/

namespace TestPurelib.Geometry.BoxConvex

open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)

/-- The original plane affine point stays in the original box for arbitrary inputs. -/
theorem arbitrary (box : Box) (q p : Point Fraction.Rational)
    (hq : box.StrictContains ⟨q.x, q.y⟩) (hp : box.Contains ⟨p.x, p.y⟩)
    (s : Fraction.Rational) (lower : 0 ≤ s) (upper : s < 1) :
    box.StrictContains ⟨(Affine.affineCombination (1 - s) q s p).x,
      (Affine.affineCombination (1 - s) q s p).y⟩ :=
  Box.strictContains_affine hq hp lower upper

/-- Parameter zero retains a strict point even when the other endpoint is a corner. -/
theorem zero_corner : Box.unit.StrictContains
    ⟨(1 - 0) * (1 / 2 : Fraction.Rational) + 0 * 0,
      (1 - 0) * (1 / 2 : Fraction.Rational) + 0 * 1⟩ := by
  apply Box.strictContains_affine (q := ⟨1 / 2, 1 / 2⟩) (p := ⟨0, 1⟩)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals decide

/-- The midpoint toward a corner remains strict, with tied resulting coordinates. -/
theorem corner_tie : Box.unit.StrictContains
    ⟨(1 - 1 / 2) * (1 / 2 : Fraction.Rational) + (1 / 2) * 0,
      (1 - 1 / 2) * (1 / 2 : Fraction.Rational) + (1 / 2) * 0⟩ := by
  apply Box.strictContains_affine (q := ⟨1 / 2, 1 / 2⟩) (p := ⟨0, 0⟩)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals decide

end TestPurelib.Geometry.BoxConvex
