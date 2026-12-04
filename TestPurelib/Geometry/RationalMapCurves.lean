module

import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Tactic.Ring

/-!
# Genuine quotient curves from original map coordinate restrictions

The two coordinates have different nonconstant denominators. The supplied
restrictions, converted tables, original output curve and actual differential
remain retained through all-input point/domain/tangent laws and closed
readings. A constant rank-zero map exercises the absence of an inverse
requirement independently of this nonconstant example.
-/

namespace TestPurelib.Geometry.RationalMapCurves

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original two-coordinate map has distinct actual coordinate denominator owners. -/
private def map : RationalMap :=
  ⟨RationalFunction.div (RationalFunction.coordinate 0)
      (RationalFunction.add (RationalFunction.constant 1)
        (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 0))),
    RationalFunction.div (RationalFunction.coordinate 1)
      (RationalFunction.add (RationalFunction.constant 1) (RationalFunction.coordinate 0))⟩

/-- Retain the original horizontal first-coordinate quotient. -/
private def first := map.x.horizontal 2

/-- Retain the original horizontal second-coordinate quotient separately. -/
private def second := map.y.horizontal 2

/-- Adopt both same supplied original restrictions before converting their coefficient tables. -/
private def adopted := RationalMap.Horizontal.ofRestrictions map 2 first second rfl rfl

/-- The original output curve supplies its retained genuine numerator and denominator derivatives. -/
private def differential := RationalCurve.Differential.ofCurve adopted.curve

/-- The original map supplies its same retained actual coefficient partial bank. -/
private def expressions := RationalMap.Expressions.ofMap map

/-- The supplied full original bank retains exactly the same materialized first-bank constructor result. -/
example : expressions.first = RationalMap.FirstDerivatives.ofMap map := RationalMap.Expressions.ofMap_first map

/-- Both retained original restrictions are adopted literally. -/
example : adopted.first = first ∧ adopted.second = second := ⟨rfl, rfl⟩

/-- The original common-denominator construction retains both distinct denominator tables. -/
example : adopted.curve.denominator = adopted.firstDenominator * adopted.secondDenominator :=
  adopted.curve_denominator

/-- Every actual original domain point gives the retained curve's genuine source reading. -/
example (time : Rational) (defined : map.Defined (⟨time, 2⟩ : Point Rational)) :
    adopted.curve.point time =
      (⟨(map.eval (⟨time, 2⟩ : Point Rational)).x, (map.eval (⟨time, 2⟩ : Point Rational)).y⟩ : Canonical) :=
  adopted.point time defined

/-- Every retained original quotient differential reads the genuine same-map coordinate partials. -/
example (supplied : adopted.curve.Differential) (time : Rational)
    (defined : map.Defined (⟨time, 2⟩ : Point Rational)) :
    supplied.tangent time =
      (⟨((expressions.first.get 0).get 0).eval (Point.environment (⟨time, 2⟩ : Point Rational)),
        ((expressions.first.get 0).get 1).eval (Point.environment (⟨time, 2⟩ : Point Rational))⟩ : Canonical) :=
  adopted.tangent supplied expressions time defined

/-- The same supplied original full bank contributes its stored first view without constructing unused map data. -/
example (supplied : adopted.curve.Differential) (time : Rational)
    (defined : map.Defined (⟨time, 2⟩ : Point Rational)) :
    supplied.tangent time =
      (⟨((expressions.first.get 0).get 0).eval (Point.environment (⟨time, 2⟩ : Point Rational)),
        ((expressions.first.get 0).get 1).eval (Point.environment (⟨time, 2⟩ : Point Rational))⟩ : Canonical) :=
  adopted.tangent_of_partials supplied expressions.first expressions.first_eq time defined

/-- The actual product denominator keeps exactly both original map denominator conditions. -/
example (time : Rational) : adopted.curve.denominatorAt time ≠ 0 ↔
    map.Defined (⟨time, 2⟩ : Point Rational) := adopted.defined_iff time

/-- The same original map admits the actual source point without a reconstructed curve. -/
private theorem origin_admitted : map.Defined (⟨0, 2⟩ : Point Rational) := by decide

/-- The actual original point reads both different-denominator coordinate quotients. -/
example : adopted.curve.point 0 = (⟨0, 2⟩ : Canonical) := by
  rewrite [adopted.point 0 origin_admitted]
  decide

/-- The supplied original derivative cache reads both genuine nonconstant coordinate derivatives. -/
example : differential.tangent 0 = (⟨1, -2⟩ : Canonical) := by
  rewrite [adopted.tangent differential expressions 0 origin_admitted,
    expressions.first_eq 0 0, expressions.first_eq 0 1]
  decide

/-- A singular original coordinate remains a genuine excluded denominator of the actual output curve. -/
example : ¬ adopted.curve.denominatorAt (-1) ≠ 0 := by
  intro defined
  have original := (adopted.defined_iff (-1)).mp defined
  exact (by decide : ¬ map.Defined (⟨-1, 2⟩ : Point Rational)) original

/-- A constant original map has zero Jacobian and requires no inverse to construct its actual quotient curve. -/
private def constant : RationalMap := ⟨RationalFunction.constant 3, RationalFunction.constant (-2)⟩

/-- The actual rank-zero coordinate restriction still retains its original map and ordinate. -/
private def constantCurve := RationalMap.Horizontal.ofMap constant 7

/-- The genuine original constant curve differential is retained independently of map rank. -/
private def constantDifferential := RationalCurve.Differential.ofCurve constantCurve.curve

/-- The actual rank-zero map computes only its four original first partials. -/
private def constantPartials := RationalMap.FirstDerivatives.ofMap constant

/-- Both constant original denominators are admitted at every original rational time. -/
private theorem constant_admitted (time : Rational) : constant.Defined (⟨time, 7⟩ : Point Rational) :=
  ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _⟩

/-- The actual rank-zero output differential reads the same original first-only bank at every admitted time. -/
example (time : Rational) :
    constantDifferential.tangent time =
      (⟨((constantPartials.get 0).get 0).eval (Point.environment (⟨time, 7⟩ : Point Rational)),
        ((constantPartials.get 0).get 1).eval (Point.environment (⟨time, 7⟩ : Point Rational))⟩ : Canonical) :=
  constantCurve.tangent_of_partials constantDifferential constantPartials
    (RationalMap.FirstDerivatives.ofMap_equations constant) time (constant_admitted time)

/-- The original rank-zero map produces its actual same constant point at every original time. -/
example (time : Rational) : constantCurve.curve.point time = (⟨3, -2⟩ : Canonical) := by
  rewrite [constantCurve.point time (constant_admitted time)]
  change (⟨(RationalFunction.constant 3).eval (Point.environment (⟨time, 7⟩ : Point Rational)),
    (RationalFunction.constant (-2)).eval (Point.environment (⟨time, 7⟩ : Point Rational))⟩ : Canonical) = _
  rewrite [RationalFunction.eval_constant, RationalFunction.eval_constant]
  rfl

/-- The actual supplied derivative of the rank-zero restriction vanishes at every original rational time. -/
example (time : Rational) : constantDifferential.tangent time = 0 := by
  rewrite [constantCurve.tangent constantDifferential (RationalMap.Expressions.ofMap constant) time
    (constant_admitted time), RationalMap.Expressions.first_eq, RationalMap.Expressions.first_eq]
  change (⟨((RationalFunction.constant 3).derivative 0).eval (Point.environment (⟨time, 7⟩ : Point Rational)),
    ((RationalFunction.constant (-2)).derivative 0).eval
      (Point.environment (⟨time, 7⟩ : Point Rational))⟩ : Canonical) = _
  rewrite [RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant]
  rfl

/-- One actual original clearing bank is shared by both coordinate constructions. -/
private def clearing := RationalFunction.Composition.Source.ofCoordinates (Point.environment map)

/-- The original outer map combines both inputs and has a constant second coordinate. -/
private def outer : RationalMap :=
  ⟨RationalFunction.add (RationalFunction.coordinate 0) (RationalFunction.coordinate 1),
    RationalFunction.constant 5⟩

/-- The actual guarded map constructor retains the original output point and both original construction banks. -/
private def composed := RationalMap.Composition.Realization.ofMaps outer map clearing

/-- Retain the actual supplied original output partial bank, including its possibly singular Jacobian. -/
private def composedExpressions := RationalMap.Expressions.ofMap composed.1

/-- The actual singular outer map supplies only its same genuine first partials. -/
private def outerPartials := RationalMap.FirstDerivatives.ofMap outer

/-- A literal original composition can instead retain those same original input owners and shared guard bank. -/
private def literal := RationalMap.Composition.Realization.ofOriginal outer map clearing (outer.compose map) rfl

/-- Literal construction provenance has the same original admitted-point readback. -/
example (point : Point Rational) (sourceDefined : map.Defined point)
    (outerDefined : outer.Defined (map.eval point)) :
    (outer.compose map).eval point = outer.eval (map.eval point) := literal.eval point sourceDefined outerDefined

/-- The actual output map keeps exactly both original denominator domains and the original outer image domain. -/
example (point : Point Rational) : composed.1.Defined point ↔ map.Defined point ∧ outer.Defined (map.eval point) :=
  RationalMap.Composition.Realization.ofMaps_defined_iff outer map clearing point

/-- Every admitted source point reads the same successive original map images. -/
example (point : Point Rational) (sourceDefined : map.Defined point)
    (outerDefined : outer.Defined (map.eval point)) : composed.1.eval point = outer.eval (map.eval point) :=
  composed.2.eval point sourceDefined outerDefined

/-- The retained actual output bank obeys the original all-input quotient chain law without a rank premise. -/
example (point : Point Rational) (sourceDefined : map.Defined point)
    (outerDefined : outer.Defined (map.eval point)) (direction component : Fin 2) :
    ((composedExpressions.first.get direction).get component).eval (Point.environment point) =
      (((RationalMap.Expressions.ofMap outer).first.get 0).get component).eval
          (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 0).eval (Point.environment point) +
      (((RationalMap.Expressions.ofMap outer).first.get 1).get component).eval
          (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 1).eval (Point.environment point) :=
  composed.2.first_compose (RationalMap.Expressions.ofMap outer) expressions composedExpressions point
    sourceDefined outerDefined direction component

/-- First-only and original full-bank views obey the same genuine all-input composition chain law. -/
example (point : Point Rational) (sourceDefined : map.Defined point)
    (outerDefined : outer.Defined (map.eval point)) (direction component : Fin 2) :
    ((composedExpressions.first.get direction).get component).eval (Point.environment point) =
      ((outerPartials.get 0).get component).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 0).eval (Point.environment point) +
      ((outerPartials.get 1).get component).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 1).eval (Point.environment point) :=
  composed.2.first_compose_of_partials outerPartials (RationalMap.FirstDerivatives.ofMap_equations outer)
    expressions.first expressions.first_eq composedExpressions.first composedExpressions.first_eq
    point sourceDefined outerDefined direction component

/-- The original singular outer map has zero signed determinant on every genuine coordinate domain. -/
private theorem outer_determinant_zero (point : Point Rational) (defined : outer.Defined point) :
    (RationalMap.Expressions.ofMap outer).determinant.eval (Point.environment point) = 0 := by
  let bank := RationalMap.Expressions.ofMap outer
  have lower (direction : Fin 2) : ((bank.first.get direction).get 1).eval (Point.environment point) = 0 := by
    rewrite [bank.first_eq]
    change ((RationalFunction.constant (5 : Rational)).derivative direction).eval (Point.environment point) = 0
    exact RationalFunction.derivative_eval_constant direction (Point.environment point) 5
  rewrite [bank.determinant_eval point defined, bank.jacobian_eq]
  change ((bank.first.get 0).get 0).eval (Point.environment point) *
      ((bank.first.get 1).get 1).eval (Point.environment point) -
    ((bank.first.get 1).get 0).eval (Point.environment point) *
      ((bank.first.get 0).get 1).eval (Point.environment point) = 0
  rewrite [lower 1, lower 0]
  ring1

/-- The same guarded result preserves the actual zero determinant without discarding its original source poles. -/
example (point : Point Rational) (sourceDefined : map.Defined point)
    (outerDefined : outer.Defined (map.eval point)) :
    composedExpressions.determinant.eval (Point.environment point) = 0 := by
  have actual := composed.2.determinant_compose (RationalMap.Expressions.ofMap outer) expressions
    composedExpressions point sourceDefined outerDefined
  rewrite [outer_determinant_zero (map.eval point) outerDefined] at actual
  exact actual.trans (by ring1)

/-- A rank-zero outer map consumes those same original source clearing caches. -/
private def constantComposed := RationalMap.Composition.Realization.ofMaps constant map clearing

/-- Both unused coordinates retain the original source pole in the actual rank-zero output map. -/
example : ¬ constantComposed.1.Defined (⟨-1, 2⟩ : Point Rational) := by
  intro defined
  have original := (RationalMap.Composition.Realization.ofMaps_defined_iff constant map clearing _).mp defined
  exact (by decide : ¬ map.Defined (⟨-1, 2⟩ : Point Rational)) original.1

end TestPurelib.Geometry.RationalMapCurves
