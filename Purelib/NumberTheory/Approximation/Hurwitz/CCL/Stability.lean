module

public import Purelib.Data.GaussianInt.Division.Nearest
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Rounding.Nearest
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Box-uniform nearest Gaussian integer and Hurwitz digit stability -/

public section
namespace Purelib.NumberTheory.Approximation.Hurwitz.CCL

open Purelib.Data
open Purelib.Geometry
open Purelib.Data.GaussianInt.Nearest (nearest)
open Purelib.Data.GaussianInt.Division.Nearest (digit)
open Purelib.Data.Rat.Rounding

/-- Coordinatewise nearest-integer selection preserves weak order, including at a tie. -/
private theorem nearestCoordinate_mono {a b : Rat.Fraction.Rational} (ordered : a ≤ b) :
    Nearest.nearestCoordinate a ≤ Nearest.nearestCoordinate b :=
  (Floor.intCast_le_iff_floor _ _).mp ((Floor.intCast_floor_le _).trans
    (Rat.Fraction.Order.Arithmetic.add_le_add_right_direct ordered _))

/-- Coincident lower and upper digit readings certify the full closed coordinate interval. -/
private theorem coordinate_eq {a x b : Rat.Fraction.Rational}
    (lower : a ≤ x) (upper : x ≤ b) (same : Nearest.nearestCoordinate a = Nearest.nearestCoordinate b) :
    Nearest.nearestCoordinate x = Nearest.nearestCoordinate a :=
  Int.le_antisymm ((nearestCoordinate_mono upper).trans_eq same.symm) (nearestCoordinate_mono lower)

/-- Agreement of the two opposite corner nearest Gaussian integers certifies every point in the closed box.

The original coordinatewise half-integer tie convention applies to both closed endpoints. -/
theorem nearest_of_box {box : Rational.Box} {z : Gaussian.Basic.Canonical}
    (corners : nearest box.anchor = nearest (Rational.Box.Bounds.oppositeCorner box))
    (inside : box.Contains z) : nearest z = nearest box.anchor := by
  apply GaussianInt.ext
  · exact coordinate_eq inside.1 inside.2.1 (congrArg GaussianInt.re corners)
  · exact coordinate_eq inside.2.2.1 inside.2.2.2 (congrArg GaussianInt.im corners)

/-- Agreement of the two opposite corner digits certifies every Gaussian fraction reading in the closed box. -/
theorem digit_of_box {box : Rational.Box} {f : GaussianInt.Fraction}
    (corners : nearest box.anchor = nearest (Rational.Box.Bounds.oppositeCorner box))
    (inside : box.Contains f.value) : digit f = nearest box.anchor :=
  nearest_of_box corners inside

end Purelib.NumberTheory.Approximation.Hurwitz.CCL
end
