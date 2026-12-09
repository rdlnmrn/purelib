module

public import Purelib.Geometry.Rational.Box.Boundary
public import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Ordered corners of a concentric rational square

The four exact Gaussian corners run counterclockwise from the bottom left.
Nonnegative half-width puts them in their same symmetric square, and every
corner lies on its displayed boundary.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square

open Purelib.Data
open Purelib.Data.Rat

/-- The bottom-left, bottom-right, top-right and top-left corners of a square centered at zero. -/
@[expose] def corner (radius : Fraction.Rational) (index : Fin 4) : Gaussian.Basic.Canonical :=
  if index.val = 0 then ⟨-radius, -radius⟩
  else if index.val = 1 then ⟨radius, -radius⟩
  else if index.val = 2 then ⟨radius, radius⟩
  else ⟨-radius, radius⟩

/-- Every ordered corner belongs to the same symmetric square at its nonnegative radius. -/
theorem corner_inside (radius : Fraction.Rational) (nonnegative : 0 ≤ radius) (index : Fin 4) :
    (Box.symmetric radius nonnegative).Contains (corner radius index) := by
  have reversed : -radius ≤ radius :=
    (Fraction.Order.Arithmetic.neg_le_neg_direct nonnegative).trans nonnegative
  unfold corner
  split
  · exact ⟨Fraction.Order.Basic.le_refl _, reversed, Fraction.Order.Basic.le_refl _, reversed⟩
  · split
    · exact ⟨reversed, Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _, reversed⟩
    · split
      · exact ⟨reversed, Fraction.Order.Basic.le_refl _, reversed, Fraction.Order.Basic.le_refl _⟩
      · exact ⟨Fraction.Order.Basic.le_refl _, reversed, reversed, Fraction.Order.Basic.le_refl _⟩

/-- Every ordered corner lies on its same symmetric square's actual boundary. -/
theorem corner_onBoundary (radius : Fraction.Rational) (nonnegative : 0 ≤ radius) (index : Fin 4) :
    Box.Boundary.OnBoxBoundary (Box.symmetric radius nonnegative) (corner radius index) := by
  refine ⟨corner_inside radius nonnegative index, ?_⟩
  unfold corner
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

end Purelib.Geometry.Rational.Box.Square
