module

public import Purelib.Geometry.Surfaces.Implicit.ValueRange
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
public import Purelib.Data.Vector.Basic

/-!
# Local sign tests for an implicit polynomial

The range test excludes an empty box of the zero set or passes its
original enclosure to the directional tests. A derivative with a
uniform strict sign certifies a regular direction. When every certified
range includes zero, the local test retains all four intervals.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- The three original derivative polynomials and their signed whole-box intervals.

The regularity test reads the same retained intervals. Subsequent
second differentiation reuses the stored first derivative polynomials.
-/
public structure DerivativeRanges (equation : Sparse Rational 3) (box : Box) where
  /-- Materialized first derivative polynomial at each original spatial coordinate. -/
  polynomials : VectorData (Sparse Rational 3) 3
  /-- Each retained polynomial is the actual coordinate derivative. -/
  polynomials_eq : ∀ direction, polynomials.get direction = equation.coordinateDerivative direction
  /-- One materialized range per original spatial coordinate. -/
  bounds : VectorData Bounds 3
  /-- Each retained interval encloses the derivative at exactly its selected coordinate. -/
  bounds_eq : ∀ direction, bounds.get direction = (equation.coordinateDerivative direction).enclose box.axis

namespace DerivativeRanges

/-- Compute each original first derivative once and retain its interval on the same box. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) : DerivativeRanges equation box := by
  let entries := fun direction => equation.coordinateDerivative direction
  let polynomials := VectorData.Basic.vectorOfFn entries
  let intervals := fun direction => (polynomials.get direction).enclose box.axis
  refine ⟨polynomials, VectorData.Basic.vectorOfFn_apply entries, VectorData.Basic.vectorOfFn intervals, ?_⟩
  intro direction
  rw [VectorData.Basic.vectorOfFn_apply intervals direction]
  dsimp only [intervals, polynomials]
  rw [VectorData.Basic.vectorOfFn_apply entries direction]

/-- The retained interval contains the directional derivative everywhere in the original box. -/
public theorem contains {equation : Sparse Rational 3} {box : Box} (saved : DerivativeRanges equation box)
    (direction : Fin 3) {point : Fin 3 → Rational} (inside : box.Contains point) :
    (saved.bounds.get direction).Contains ((equation.coordinateDerivative direction).eval point) := by
  rewrite [saved.bounds_eq direction]
  exact (equation.coordinateDerivative direction).eval_mem_enclose box.axis point inside

/-- The original whole-box range contains the value of its retained derivative polynomial. -/
public theorem containsPolynomial {equation : Sparse Rational 3} {box : Box} (saved : DerivativeRanges equation box)
    (axis : Fin 3) {point : Fin 3 → Rational} (inside : box.Contains point) :
    (saved.bounds.get axis).Contains ((saved.polynomials.get axis).eval point) := by
  rw [saved.polynomials_eq]
  exact saved.contains axis inside

/-- A strict derivative sign certifies a nonzero partial at every rational point in the original box. -/
public theorem derivative_ne_zero {equation : Sparse Rational 3} {box : Box}
    (saved : DerivativeRanges equation box) (direction : Fin 3)
    (sign : StrictSign (saved.bounds.get direction)) {point : Fin 3 → Rational}
    (inside : box.Contains point) : (equation.coordinateDerivative direction).eval point ≠ 0 :=
  sign.ne_zero (saved.contains direction inside)

end DerivativeRanges

set_option genInjectivity false in
/-- The result of the signed value and directional derivative tests on one box.

A regular direction alone leaves the geometry of its boundary intersections
to separate crossing tests. The unresolved branch retains every computed
range and the failed strict-sign conditions as zero containment.
-/
public inductive LocalInspection (equation : Sparse Rational 3) (box : Box) where
  /-- The value interval excludes zero throughout the box. -/
  | excluded (values : ValueRange equation box) (sign : StrictSign values.range)
  /-- The value interval includes zero and an original derivative has a uniform strict sign. -/
  | regular (values : ValueRange equation box) (possible : values.range.Contains 0)
      (derivatives : DerivativeRanges equation box) (direction : Fin 3)
      (sign : StrictSign (derivatives.bounds.get direction))
  /-- The value and all derivative intervals include zero. -/
  | unresolved (values : ValueRange equation box) (possible : values.range.Contains 0)
      (derivatives : DerivativeRanges equation box)
      (unclear : ∀ direction : Fin 3, (derivatives.bounds.get direction).Contains 0)

namespace LocalInspection

set_option genInjectivity false in
/-- Keep a signed original direction or zero containment in every original interval. -/
private inductive DirectionInspection {arity : Nat} (entries : Fin arity → Bounds) where
  /-- An original direction whose computed interval excludes zero. -/
  | signed (direction : Fin arity) (sign : StrictSign (entries direction))
  /-- The computed range includes zero in every original direction. -/
  | unclear (contains : ∀ direction, (entries direction).Contains 0)

/-- Scan the original finite direction order without recomputing any entry. -/
private def inspectDirections : {arity : Nat} → (entries : Fin arity → Bounds) → DirectionInspection entries
  | 0, _ => .unclear (fun direction => Fin.elim0 direction)
  | _ + 1, entries =>
      match StrictSign.check (entries 0) with
      | .signed sign => .signed 0 sign
      | .possible first =>
          match inspectDirections (fun direction => entries direction.succ) with
          | .signed direction sign => .signed direction.succ sign
          | .unclear rest => .unclear (Fin.cases first rest)

/-- Inspect a box against its original equation and retain every computed bound.

The value test runs first. When its interval includes zero, the derivative
test keeps the first successful direction in coordinate order or reports all
three unresolved ranges.
-/
public def inspect (equation : Sparse Rational 3) (box : Box) : LocalInspection equation box :=
  let values := ValueRange.ofEquation equation box
  match StrictSign.check values.range with
  | .signed sign => .excluded values sign
  | .possible possible =>
      let derivatives := DerivativeRanges.ofEquation equation box
      match inspectDirections derivatives.bounds.get with
      | .signed direction sign => .regular values possible derivatives direction sign
      | .unclear unclear => .unresolved values possible derivatives unclear

end LocalInspection

end Purelib.Geometry.Surfaces.Implicit
