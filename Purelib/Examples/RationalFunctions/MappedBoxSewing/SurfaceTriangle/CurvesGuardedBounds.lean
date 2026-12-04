module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

import Purelib.RationalFunctions.Multivariate.Composition.Realization

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.GuardedBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition

/-- Literal and guarded scalar caches derive the unit floor of the same polynomial charts.

Each actual coordinate and outer denominator reads one. The original
realization branch uses its retained lower-bound law; the guarded branch
uses its own clearing degree and the squared denominator identity.
-/
private theorem realized_floor {coordinates : Fin 2 → RationalFunction 2} {source : Source coordinates}
    {input : RationalFunction 2} {result : RationalFunction 2} (retained : Realization input source result)
    (environment : Fin 2 → Rational)
    (coordinateOne : ∀ axis, (coordinates axis).denominator.eval environment = 1)
    (outerOne : input.denominator.eval (fun axis => (coordinates axis).eval environment) = 1) :
    1 ≤ result.denominator.eval environment ^ 2 := by
  cases retained with
  | original same =>
      have lower := (Realization.original (source := source) same).denominator_lower environment
        (fun axis => (coordinateOne axis).symm.le) (outerOne.symm ▸ (by decide : (0 : Rational) ≤ 1))
      rewrite [outerOne] at lower
      have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
      rewrite [one_pow] at squared
      exact squared
  | guarded bank same =>
      have sourceOne : source.denominator.eval environment = 1 := by
        rewrite [source.denominator_eq, Sparse.eval_mul, coordinateOne 0, coordinateOne 1]
        rfl
      have defined : source.Defined environment := by
        apply (source.defined_iff environment).mpr
        rewrite [sourceOne]
        decide
      have lower := bank.denominator_sq_lower environment defined 1 1 (by decide)
        (by rewrite [sourceOne]; decide) (by rewrite [outerOne]; decide)
      rewrite [one_pow] at lower
      exact same.symm ▸ lower

/-- Each same original source-side coordinate retains its actual unit polynomial denominator at every parameter. -/
private theorem coordinate_one (index : Fin 2) (axis : Fin 2) (point : Point Rational) :
    (Point.environment (parameterMaps.get (index.castLE (by decide))) axis).denominator.eval
      (Point.environment point) = 1 := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) index
  · refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) axis <;>
      change (Sparse.constant (1 : Rational)).eval _ = 1 <;> exact Sparse.eval_constant _ _
  · refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) axis <;>
      change (Sparse.constant (1 : Rational)).eval _ = 1 <;> exact Sparse.eval_constant _ _

/-- The first retained guarded chart-coordinate quotient has its genuine uniform source-domain floor. -/
public theorem first_floor (index : Fin 2) (point : Point Rational) :
    1 ≤ (positions.get index).1.x.denominator.eval (Point.environment point) ^ 2 :=
  realized_floor (positions.get index).2.first (Point.environment point)
    (fun axis => coordinate_one index axis point) (by
      change (Sparse.constant (1 : Rational)).eval _ = 1
      exact Sparse.eval_constant _ _)

/-- The second retained chart-coordinate quotient has the same genuine floor with its own original cache. -/
public theorem second_floor (index : Fin 2) (point : Point Rational) :
    1 ≤ (positions.get index).1.y.denominator.eval (Point.environment point) ^ 2 :=
  realized_floor (positions.get index).2.second (Point.environment point)
    (fun axis => coordinate_one index axis point) (by
      change (Sparse.constant (1 : Rational)).eval _ = 1
      exact Sparse.eval_constant _ _)

/-- The same original horizontal quotient inherits both squared floors from its retained scalar chart caches. -/
private theorem curve_floor (index : Fin 2) (time : Rational) :
    1 ≤ ((curves.get index).curve.denominatorAt time).normSq := by
  have actual := (curves.get index).denominator_sq_lower time 1 1 (by decide) (by decide)
    (first_floor index (⟨time, 0⟩ : Point Rational)) (second_floor index (⟨time, 0⟩ : Point Rational))
  exact actual

/-- The actual uniform quotient floor excludes the old curve denominator without a new preparation or scan. -/
private theorem curve_nonzero (index : Fin 2) (time : Rational) :
    (curves.get index).curve.denominatorAt time ≠ 0 := by
  intro zero
  have lower := curve_floor index time
  rewrite [zero] at lower
  change (1 : Rational) ≤ 0 at lower
  exact (by decide : ¬ (1 : Rational) ≤ 0) lower

/-- The existing exact domain equivalence returns both original coordinate domains at the same side parameter. -/
private theorem coordinate_domains (index : Fin 2) (time : Rational) :
    (positions.get index).1.Defined (⟨time, 0⟩ : Point Rational) :=
  ((curves.get index).defined_iff time).mp (curve_nonzero index time)

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.GuardedBounds

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
