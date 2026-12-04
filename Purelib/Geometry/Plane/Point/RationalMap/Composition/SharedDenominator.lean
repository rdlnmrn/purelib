module

public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Rational.Homogeneous
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

/-! # Rational map composition with an already shared source denominator -/

namespace Purelib.Geometry.Plane.Point.RationalMap.Composition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- One clearing degree bounds both source coefficient tables of a rational coordinate. -/
private def coordinateDegree (coordinate : RationalFunction 2) : Nat :=
  max coordinate.numerator.totalDegree coordinate.denominator.totalDegree

/-- Use the same clearing degree at both original output coordinates. -/
private def sharedDegree (outer : RationalMap) : Nat :=
  max (coordinateDegree outer.x) (coordinateDegree outer.y)

/-- Clear one original coefficient table by the source's already shared denominator. -/
private def clear (polynomial : Sparse Rational 2) (inner : RationalMap) (degree : Nat) :
    Sparse Rational 2 :=
  Sparse.mul (polynomial.homogeneousSubstitute inner.x.numerator inner.y.numerator inner.x.denominator degree)
    inner.x.denominator

/-- Compute a compact map for the original composition with a common source denominator.

Both coordinates use one bounded homogeneous clearing degree and retain
one extra source factor to preserve its guard even when the outer
coordinate is constant.
-/
public def withSharedDenominator (outer inner : RationalMap)
    (_shared : inner.x.denominator = inner.y.denominator) : RationalMap :=
  let degree := sharedDegree outer
  ⟨⟨clear outer.x.numerator inner degree, clear outer.x.denominator inner degree⟩,
    ⟨clear outer.y.numerator inner degree, clear outer.y.denominator inner degree⟩⟩

/-- A common denominator in the outer map is preserved in the resulting compact map. -/
public theorem withSharedDenominator_denominators (outer inner : RationalMap)
    (innerShared : inner.x.denominator = inner.y.denominator)
    (outerShared : outer.x.denominator = outer.y.denominator) :
    (withSharedDenominator outer inner innerShared).x.denominator =
      (withSharedDenominator outer inner innerShared).y.denominator := by
  change clear outer.x.denominator inner (sharedDegree outer) =
    clear outer.y.denominator inner (sharedDegree outer)
  rw [outerShared]

/-- The compact coordinate is defined and reads the original composition on both actual domains. -/
private theorem coordinate_read (outer : RationalFunction 2) (inner : RationalMap)
    (shared : inner.x.denominator = inner.y.denominator) (degree : Nat)
    (bounded : coordinateDegree outer ≤ degree) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (environment (inner.eval point))) :
    let result : RationalFunction 2 := ⟨clear outer.numerator inner degree, clear outer.denominator inner degree⟩
    result.Defined (environment point) ∧
      result.eval (environment point) = outer.eval (environment (inner.eval point)) := by
  let env := environment point
  let source := environment inner
  let denom := inner.x.denominator.eval env
  have denomNe : denom ≠ 0 := innerDefined.1
  have defined := inner.coordinate_defined point innerDefined
  have common : (source 0).denominator = (source 1).denominator := shared
  have clearRead (poly : Sparse Rational 2) (bound : poly.totalDegree ≤ degree) :
      (clear poly inner degree).eval env =
        (poly.eval (environment (inner.eval point)) * denom ^ degree) * denom := by
    have result := poly.homogeneousSubstitute_eval_shared source common degree bound env defined
    have value := poly.eval_congr (fun index => (source index).eval env) (environment (inner.eval point))
      (fun index => (inner.coordinate_eval point index).symm)
    change (Sparse.mul (poly.homogeneousSubstitute (source 0).numerator (source 1).numerator
      (source 0).denominator degree) (source 0).denominator).eval env = _
    rw [Sparse.eval_mul, result, value]
    rfl
  have numerator := clearRead outer.numerator ((Nat.Order.le_max_left _ _).trans bounded)
  have denominator := clearRead outer.denominator ((Nat.Order.le_max_right _ _).trans bounded)
  have clearedNe : (clear outer.denominator inner degree).eval env ≠ 0 := by
    rw [denominator]
    exact Fraction.Field.mul_ne_zero_direct
      (Fraction.Field.mul_ne_zero_direct outerDefined (Fraction.Field.pow_ne_zero_direct _ denomNe _)) denomNe
  refine ⟨clearedNe, ?_⟩
  change (clear outer.numerator inner degree).eval env / (clear outer.denominator inner degree).eval env =
    outer.numerator.eval (environment (inner.eval point)) / outer.denominator.eval (environment (inner.eval point))
  apply Fraction.Field.div_eq_div_of_cross_mul clearedNe outerDefined
  rw [numerator, denominator]
  ring1

/-- The compact map reads the same successive original maps at every admitted input. -/
public theorem withSharedDenominator_read (outer inner : RationalMap)
    (shared : inner.x.denominator = inner.y.denominator) (point : Point Rational)
    (innerDefined : inner.Defined point) (outerDefined : outer.Defined (inner.eval point)) :
    (withSharedDenominator outer inner shared).Defined point ∧
      (withSharedDenominator outer inner shared).eval point = outer.eval (inner.eval point) := by
  let degree := sharedDegree outer
  have first := coordinate_read outer.x inner shared degree (Nat.Order.le_max_left _ _) point
    innerDefined outerDefined.1
  have second := coordinate_read outer.y inner shared degree (Nat.Order.le_max_right _ _) point
    innerDefined outerDefined.2
  exact ⟨⟨first.1, second.1⟩, Point.ext first.2 second.2⟩

/-- The compact scalar and original composition have the same formal coefficient cross-products. -/
private theorem coordinate_identity (outer : RationalFunction 2) (inner : RationalMap)
    (shared : inner.x.denominator = inner.y.denominator) (degree : Nat)
    (bounded : coordinateDegree outer ≤ degree) (point : Point Rational) (innerDefined : inner.Defined point) :
    let result : RationalFunction 2 := ⟨clear outer.numerator inner degree, clear outer.denominator inner degree⟩
    result.Identity (outer.compose (environment inner)) := by
  let source := environment inner
  let denominator := inner.x.denominator
  let numerator := outer.numerator.homogeneousSubstitute inner.x.numerator inner.y.numerator denominator degree
  let divisor := outer.denominator.homogeneousSubstitute inner.x.numerator inner.y.numerator denominator degree
  let originalNum := outer.numerator.substitute source
  let originalDen := outer.denominator.substitute source
  have same : (source 0).denominator = (source 1).denominator := shared
  have first := outer.numerator.homogeneousSubstitute_identity_shared source same degree
    ((Nat.Order.le_max_left _ _).trans bounded) (environment point) innerDefined.1
  have second := outer.denominator.homogeneousSubstitute_identity_shared source same degree
    ((Nat.Order.le_max_right _ _).trans bounded) (environment point) innerDefined.1
  change numerator * originalNum.denominator = originalNum.numerator * denominator ^ degree at first
  change divisor * originalDen.denominator = originalDen.numerator * denominator ^ degree at second
  apply congrArg Sparse.terms
  change (numerator * denominator) * (originalNum.denominator * originalDen.numerator) =
    (originalNum.numerator * originalDen.denominator) * (divisor * denominator)
  calc
    _ = denominator * (numerator * originalNum.denominator) * originalDen.numerator := by ring1
    _ = denominator * (originalNum.numerator * denominator ^ degree) * originalDen.numerator := by rw [first]
    _ = denominator * originalNum.numerator * (originalDen.numerator * denominator ^ degree) := by ring1
    _ = denominator * originalNum.numerator * (divisor * originalDen.denominator) := by rw [second]
    _ = _ := by ring1

/-- Both compact coordinates have the exact formal identities of the original rational composition.

A single admitted source point proves the retained common denominator
polynomial is nonzero. Equality certifies the actual finite coefficient
tables and hence also the original admitted coordinate partials.
-/
public theorem withSharedDenominator_identity (outer inner : RationalMap)
    (shared : inner.x.denominator = inner.y.denominator) (point : Point Rational)
    (innerDefined : inner.Defined point) :
    (withSharedDenominator outer inner shared).x.Identity (outer.compose inner).x ∧
      (withSharedDenominator outer inner shared).y.Identity (outer.compose inner).y := by
  let degree := sharedDegree outer
  exact ⟨coordinate_identity outer.x inner shared degree (Nat.Order.le_max_left _ _) point innerDefined,
    coordinate_identity outer.y inner shared degree (Nat.Order.le_max_right _ _) point innerDefined⟩

end Purelib.Geometry.Plane.Point.RationalMap.Composition
