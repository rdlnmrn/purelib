module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# Regular crossings on the original tetrahedral fibers

The original polynomial remains the bracket evaluator. A crossing
certificate can also use a positive normalization to check where an
original small residual lies and to certify its original derivative.
-/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron renaming Fiber → TetraFiber
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- Uniform control of the original bracket and transverse derivative on all complementary-face fibers. -/
public structure FiberRegularity (equation : Sparse Rational 3) (box : Box) (index : Fin 6)
    (labels : Fin 4 → Bool) where
  /-- The original residual divided by this floor bounds the distance to the retained original bracket. -/
  clockFloor : Rational
  /-- The clock floor is positive. -/
  clockFloor_pos : 0 < clockFloor
  /-- Any original closed affine clock with a bounded residual lies in the paid bracket allowance. -/
  near : ∀ (fiber : TetraFiber labels)
    (saved : Bracket (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation)) 0),
    0 ≤ saved.interval.lower → saved.interval.upper ≤ 1 → ∀ (time residual : Rational),
    0 ≤ time → time ≤ 1 →
    ratAbs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) ≤ residual →
    saved.interval.lower - residual / clockFloor ≤ time ∧
      time ≤ saved.interval.upper + residual / clockFloor
  /-- The original residual cutoff for certifying the original directional derivative. -/
  derivativeCutoff : Rational
  /-- The derivative cutoff is positive. -/
  derivativeCutoff_pos : 0 < derivativeCutoff
  /-- Half the original clock floor bounds the derivative of every sufficiently small residual. -/
  derivative_ge : ∀ (fiber : TetraFiber labels) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
    ratAbs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) < derivativeCutoff →
    clockFloor / 2 ≤ fiberDerivative equation fiber (box.tetrahedronVertices index)
      (spatialCoordinate ((fiber.atTime time lower upper).position (box.tetrahedronVertices index)))

namespace FiberRegularity

variable {equation : Sparse Rational 3} {box : Box} {index : Fin 6} {labels : Fin 4 → Bool}

/-- The original gradient has positive pairing with the actual fiber displacement at a small residual. -/
public theorem derivative_pos (regular : FiberRegularity equation box index labels) (fiber : TetraFiber labels)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (small : ratAbs (fiber.restrict (box.tetrahedronVertices index) (spatialEval equation) time) <
      regular.derivativeCutoff) :
    0 < fiberDerivative equation fiber (box.tetrahedronVertices index)
      (spatialCoordinate ((fiber.atTime time lower upper).position (box.tetrahedronVertices index))) :=
  (Field.div_pos_direct regular.clockFloor_pos (by decide +kernel)).trans_le
    (regular.derivative_ge fiber time lower upper small)

end FiberRegularity

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection
