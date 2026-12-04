module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz

/-!
# Polynomial image widths of retained inverse brackets

The original finite coefficient fold supplies a squared Lipschitz modulus.
The computed bisection depth pays a positive squared image-width request.
These laws adopt the supplied complete state vector and its exact original
refinement provenance; they do not produce a replacement polynomial map.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Bounds.Inverse

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Bounds (Horner)

/-- A larger original parameter root supplies one retained modulus for every refined inverse query.

The initial bracket refines that root, and every retained midpoint stays
inside the initial bracket. The same supplied coefficient fold therefore
bounds its actual image width without computing a local replacement fold.
-/
theorem image_width_sq_le_of_refines (polynomial : Basic.CoordinatePolynomial) {target : Rational}
    (root : Purelib.Data.Rat.Interval.Bounds) (initial : Bracket polynomial.eval target)
    (within : initial.interval.Refines root) (modulus : Horner)
    (modulus_eq : modulus = Lipschitz.denseHornerSqBounds polynomial root)
    (toleranceSq : Rational) (positive : 0 < toleranceSq)
    (states : VectorData (Bracket polynomial.eval target) (initial.sufficientDepth modulus.slope toleranceSq + 1))
    (states_eq : states = initial.refine (initial.sufficientDepth modulus.slope toleranceSq)) :
    (Bracket.latest states).image.width ^ 2 ≤ toleranceSq := by
  have refines := initial.refine_latest_refines (initial.sufficientDepth modulus.slope toleranceSq)
  rewrite [← states_eq] at refines
  have lowerInside : root.Contains (Bracket.latest states).interval.lower :=
    ⟨within.1.trans refines.1, ((Bracket.latest states).interval.valid.trans refines.2).trans within.2⟩
  have upperInside : root.Contains (Bracket.latest states).interval.upper :=
    ⟨within.1.trans (refines.1.trans (Bracket.latest states).interval.valid), refines.2.trans within.2⟩
  have reading := Lipschitz.eval_sub_sq_le polynomial root upperInside lowerInside
  have slope_eq : modulus.slope = Lipschitz.denseEvalSqLipschitzBound polynomial root :=
    congrArg Horner.slope modulus_eq
  rewrite [← (Bracket.latest states).upper_eq, ← (Bracket.latest states).lower_eq, ← slope_eq] at reading
  have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg polynomial root).2
  rewrite [← slope_eq] at nonnegative
  have small := initial.sufficientDepth_small modulus.slope toleranceSq nonnegative positive
  rewrite [← states_eq] at small
  exact reading.trans small

/-- The actual cached endpoint image width is bounded by the original polynomial's retained squared modulus.

Both newest parameters stay inside the same original input interval.
The supplied state vector keeps all original midpoint observations and
its exact construction equality; only erased proof transport identifies
its newest state with the original finite refinement reading.
-/
theorem image_width_sq_le (polynomial : Basic.CoordinatePolynomial) {target : Rational}
    (initial : Bracket polynomial.eval target) (modulus : Horner)
    (modulus_eq : modulus = Lipschitz.denseHornerSqBounds polynomial initial.interval)
    (toleranceSq : Rational) (positive : 0 < toleranceSq)
    (states : VectorData (Bracket polynomial.eval target) (initial.sufficientDepth modulus.slope toleranceSq + 1))
    (states_eq : states = initial.refine (initial.sufficientDepth modulus.slope toleranceSq)) :
    (Bracket.latest states).image.width ^ 2 ≤ toleranceSq := by
  have refines := initial.refine_latest_refines (initial.sufficientDepth modulus.slope toleranceSq)
  rewrite [← states_eq] at refines
  have lowerInside : initial.interval.Contains (Bracket.latest states).interval.lower :=
    ⟨refines.1, (Bracket.latest states).interval.valid.trans refines.2⟩
  have upperInside : initial.interval.Contains (Bracket.latest states).interval.upper :=
    ⟨refines.1.trans (Bracket.latest states).interval.valid, refines.2⟩
  have reading := Lipschitz.eval_sub_sq_le polynomial initial.interval upperInside lowerInside
  have slope_eq : modulus.slope = Lipschitz.denseEvalSqLipschitzBound polynomial initial.interval :=
    congrArg Horner.slope modulus_eq
  rewrite [← (Bracket.latest states).upper_eq, ← (Bracket.latest states).lower_eq, ← slope_eq] at reading
  have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg polynomial initial.interval).2
  rewrite [← slope_eq] at nonnegative
  have small := initial.sufficientDepth_small modulus.slope toleranceSq nonnegative positive
  rewrite [← states_eq] at small
  exact reading.trans small

end Purelib.Polynomial.Dense.Rational.Bounds.Inverse
