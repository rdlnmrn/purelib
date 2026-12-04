module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
public import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Source variation from an actual polynomial model

Two source readings share the residual of the supplied polynomial. Its
finite coefficient slope and explicit coordinate displacement bound pay
the variation between the same two original points.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)

/-- A polynomial residual and its computed coefficient slope bound two actual source readings.

Both points remain supplied inputs. Their coordinate square and displacement
bounds are explicit, so this result can pay a leaf's variation without an
assumed relation between its reading and a rectangle moment.
-/
theorem source_variation_sq_le (source : Canonical → Rational) (polynomial : Sparse Rational 2)
    (first last : Canonical) (radius distance residualBound : Rational)
    (radiusNonnegative : 0 ≤ radius) (distanceNonnegative : 0 ≤ distance)
    (firstBounds : ∀ index : Fin 2,
      (if index.val = 0 then first.re else first.im) ^ 2 ≤ radius)
    (lastBounds : ∀ index : Fin 2,
      (if index.val = 0 then last.re else last.im) ^ 2 ≤ radius)
    (movement : ∀ index : Fin 2,
      ((if index.val = 0 then first.re else first.im) -
        (if index.val = 0 then last.re else last.im)) ^ 2 ≤ distance)
    (firstResidual : (source first - polynomial.eval
      (fun index => if index.val = 0 then first.re else first.im)) ^ 2 ≤ residualBound)
    (lastResidual : (source last - polynomial.eval
      (fun index => if index.val = 0 then last.re else last.im)) ^ 2 ≤ residualBound) :
    (source first - source last) ^ 2 ≤
      3 * (residualBound + (Sparse.Bounds.bounds polynomial radius).slope * distance + residualBound) := by
  let firstEval := polynomial.eval (fun index => if index.val = 0 then first.re else first.im)
  let lastEval := polynomial.eval (fun index => if index.val = 0 then last.re else last.im)
  have slope := Sparse.Bounds.difference_sq_le polynomial radius distance radiusNonnegative distanceNonnegative
    (fun index => if index.val = 0 then first.re else first.im)
    (fun index => if index.val = 0 then last.re else last.im) firstBounds lastBounds movement
  have combined := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct firstResidual slope) lastResidual)
    (by decide : (0 : Rational) ≤ 3)
  calc
    _ = ((source first - firstEval) + (firstEval - lastEval) - (source last - lastEval)) ^ 2 := by ring1
    _ ≤ 3 * ((source first - firstEval) ^ 2 + (firstEval - lastEval) ^ 2 +
        (-(source last - lastEval)) ^ 2) := Bounds.Square.Boundary.add_sq_le_three _ _ _
    _ = 3 * ((source first - firstEval) ^ 2 + (firstEval - lastEval) ^ 2 +
        (source last - lastEval) ^ 2) := by ring1
    _ ≤ _ := combined

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged

end
