module

import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Polynomial.Multivariate.Sparse.Powers

/-!
# Original rational composition through a non-affine coordinate map

The actual coordinate owners are `u=1/x` and `v=y/(1+x²)`. Their original
denominators and the outer quotient `(1+u²+v²)/(1-u)` are checked at the same
original point before the composed expression is read. A second retained
guarded construction checks distinct varying denominators, exact original
domains and the genuine first derivative chain.
-/

namespace TestPurelib.RationalFunctions.MultivariateComposition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original two-dimensional non-affine rational coordinate expressions. -/
private def coordinates (index : Fin 2) : RationalFunction 2 :=
  if index.val = 0 then ⟨Sparse.constant 1, Sparse.atom 0⟩
  else ⟨Sparse.atom 1, Sparse.add (Sparse.constant 1) (Sparse.pow (Sparse.atom 0) 2)⟩

/-- The original exact coordinate environment. -/
private def environment (index : Fin 2) : Rational := if index.val = 0 then 2 else 3

/-- The original nonconstant outer numerator polynomial. -/
private def numerator : Sparse Rational 2 :=
  Sparse.add (Sparse.constant 1) (Sparse.add (Sparse.pow (Sparse.atom 0) 2) (Sparse.pow (Sparse.atom 1) 2))

/-- The original quotient with its retained denominator pole at first coordinate one. -/
private def outer : RationalFunction 2 := ⟨numerator, Sparse.sub (Sparse.constant 1) (Sparse.atom 0)⟩

/-- Each actual original coordinate denominator is nonzero at the same original point. -/
private theorem coordinates_defined (index : Fin 2) : (coordinates index).Defined environment := by
  dsimp only [coordinates]
  split <;> decide

/-- The original first coordinate reads one half at this point. -/
private theorem first_coordinate : (coordinates 0).eval environment = 1 / 2 := by decide

/-- The original second coordinate reads three fifths at this point. -/
private theorem second_coordinate : (coordinates 1).eval environment = 3 / 5 := by decide

/-- The actual image avoids the same retained outer denominator. -/
private theorem outer_defined : outer.Defined (fun index => (coordinates index).eval environment) := by
  change (Sparse.sub (Sparse.constant (1 : Rational)) (Sparse.atom 0)).eval
    (fun index => (coordinates index).eval environment) ≠ 0
  rewrite [Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, first_coordinate]
  decide

/-- The retained numerator reads its original constant and coordinate-square terms. -/
private theorem numerator_eval (values : Fin 2 → Rational) :
    numerator.eval values = 1 + (values 0 ^ 2 + values 1 ^ 2) := by
  change (Sparse.add (Sparse.constant 1)
    (Sparse.add (Sparse.pow (Sparse.atom 0) 2) (Sparse.pow (Sparse.atom 1) 2))).eval values = _
  rewrite [Sparse.eval_add, Sparse.eval_add, Sparse.eval_constant, Sparse.eval_pow,
    Sparse.eval_pow, Sparse.eval_atom, Sparse.eval_atom]
  rfl

/-- The actual original coordinate and outer domains define the constructed rational composition. -/
example : (outer.compose coordinates).Defined environment :=
  RationalFunction.defined_compose outer coordinates environment coordinates_defined outer_defined

/-- The composed expression has its exact quotient reading through the same original rational coordinates. -/
example : (outer.compose coordinates).eval environment =
    Fraction.Cast.fromInt 161 / Fraction.Cast.fromInt 50 := by
  rewrite [RationalFunction.eval_compose outer coordinates environment coordinates_defined outer_defined]
  change numerator.eval (fun index => (coordinates index).eval environment) /
    (Sparse.sub (Sparse.constant (1 : Rational)) (Sparse.atom 0)).eval
      (fun index => (coordinates index).eval environment) = _
  rewrite [numerator_eval, Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom,
    first_coordinate, second_coordinate]
  decide

/-- The original reciprocal coordinate's zero-denominator point remains an excluded coordinate input. -/
example : ¬ (coordinates 0).Defined (fun _ => 0) := by decide

/-- The original outer first partial reads the retained coordinate image. -/
private theorem outer_first : (outer.derivative 0).eval (fun index => (coordinates index).eval environment) =
    Fraction.Cast.fromInt 211 / Fraction.Cast.fromInt 25 := by decide

/-- The original outer second partial reads the same retained coordinate image. -/
private theorem outer_second : (outer.derivative 1).eval (fun index => (coordinates index).eval environment) =
    12 / 5 := by decide

/-- The actual first-coordinate partial of the original reciprocal coordinate. -/
private theorem first_dx : ((coordinates 0).derivative 0).eval environment = -1 / 4 := by decide

/-- The actual second-coordinate partial of the same original reciprocal coordinate. -/
private theorem first_dy : ((coordinates 0).derivative 1).eval environment = 0 := by decide

/-- The actual first-coordinate partial of the original second coordinate quotient. -/
private theorem second_dx : ((coordinates 1).derivative 0).eval environment = -12 / 25 := by decide

/-- The actual second-coordinate partial of that same original coordinate quotient. -/
private theorem second_dy : ((coordinates 1).derivative 1).eval environment = 1 / 5 := by decide

/-- The non-affine composition's first partial reads its original outer and coordinate derivative chain. -/
example : ((outer.compose coordinates).derivative 0).eval environment =
    Fraction.Cast.fromInt (-1631) / Fraction.Cast.fromInt 500 := by
  rewrite [RationalFunction.derivative_eval_compose outer coordinates environment coordinates_defined outer_defined 0,
    outer_first, outer_second, first_dx, second_dx]
  decide

/-- The same original non-affine composition's actual second partial has its exact rational chain reading. -/
example : ((outer.compose coordinates).derivative 1).eval environment = 12 / 25 := by
  rewrite [RationalFunction.derivative_eval_compose outer coordinates environment coordinates_defined outer_defined 1,
    outer_first, outer_second, first_dy, second_dy]
  decide

/-- The actual original outer first-coordinate second partial reads its same retained image. -/
private theorem outer_xx : ((outer.derivative 0).derivative 0).eval
    (fun index => (coordinates index).eval environment) =
      Fraction.Cast.fromInt 944 / Fraction.Cast.fromInt 25 := by decide

/-- The actual original outer mixed partial reads its same retained image. -/
private theorem outer_yx : ((outer.derivative 0).derivative 1).eval
    (fun index => (coordinates index).eval environment) = 24 / 5 := by decide

/-- The other actual original outer mixed order reads its same retained image. -/
private theorem outer_xy : ((outer.derivative 1).derivative 0).eval
    (fun index => (coordinates index).eval environment) = 24 / 5 := by decide

/-- The actual original outer second-coordinate second partial reads its same retained image. -/
private theorem outer_yy : ((outer.derivative 1).derivative 1).eval
    (fun index => (coordinates index).eval environment) = 4 := by decide

/-- The original reciprocal coordinate's actual repeated first partial reads one quarter. -/
private theorem first_dxx : (((coordinates 0).derivative 0).derivative 0).eval environment = 1 / 4 := by decide

/-- The original second quotient coordinate's actual repeated first partial includes its denominator variation. -/
private theorem second_dxx : (((coordinates 1).derivative 0).derivative 0).eval environment =
    Fraction.Cast.fromInt 66 / Fraction.Cast.fromInt 125 := by decide

/-- The original reciprocal coordinate has zero actual mixed partial. -/
private theorem first_dyx : (((coordinates 0).derivative 0).derivative 1).eval environment = 0 := by decide

/-- The original second quotient coordinate's actual mixed partial retains its original denominator. -/
private theorem second_dyx : (((coordinates 1).derivative 0).derivative 1).eval environment = -4 / 25 := by decide

/-- The original non-affine quotient's actual repeated first partial reads the full second chain rule. -/
example : (((outer.compose coordinates).derivative 0).derivative 0).eval environment =
    Fraction.Cast.fromInt 19527 / Fraction.Cast.fromInt 2500 := by
  rewrite [RationalFunction.derivative_eval_second_compose outer coordinates environment
    coordinates_defined outer_defined 0 0,
    outer_xx, outer_yx, outer_xy, outer_yy, outer_first, outer_second,
    first_dx, second_dx, first_dxx, second_dxx]
  decide

/-- The actual mixed partial reads the original outer Hessian and non-affine coordinate variations. -/
example : (((outer.compose coordinates).derivative 0).derivative 1).eval environment =
    Fraction.Cast.fromInt (-126) / Fraction.Cast.fromInt 125 := by
  rewrite [RationalFunction.derivative_eval_second_compose outer coordinates environment
    coordinates_defined outer_defined 1 0,
    outer_xx, outer_yx, outer_xy, outer_yy, outer_first, outer_second,
    first_dy, first_dx, second_dy, second_dx,
    first_dyx, second_dyx]
  decide

namespace Guarded

open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- Two original coordinates have different varying denominator coefficient tables. -/
private def coordinates : Fin 2 → RationalFunction 2 := fun axis =>
  if axis.val = 0 then
    RationalFunction.div (RationalFunction.coordinate 0)
      (RationalFunction.add (RationalFunction.constant 1) (RationalFunction.coordinate 0))
  else
    RationalFunction.div (RationalFunction.coordinate 1)
      (RationalFunction.add (RationalFunction.constant 2) (RationalFunction.coordinate 1))

/-- Both actual original denominator factors are computed and shared once. -/
private def source := Composition.Source.ofCoordinates coordinates

/-- The outer original quotient uses both original coordinates nonlinearly. -/
private def input : RationalFunction 2 :=
  RationalFunction.div (RationalFunction.add (RationalFunction.coordinate 0) (RationalFunction.coordinate 1))
    (RationalFunction.add (RationalFunction.constant 1)
      (RationalFunction.mul (RationalFunction.coordinate 0) (RationalFunction.coordinate 1)))

/-- Retain the actual shared-denominator homogeneous composition caches. -/
private def composed := Composition.Guarded.ofInput input source

/-- The actual supplied common degree is retained from the original outer coefficient lists. -/
private def degree := max input.numerator.totalDegree input.denominator.totalDegree

/-- One materialized original first-factor power table can be supplied independently. -/
private def firstPowers := Sparse.Powers.ofPolynomial source.first degree

/-- The independently retained second-factor table has the same actual bounded degree. -/
private def secondPowers := Sparse.Powers.ofPolynomial source.second degree

/-- The original common-denominator powers are retained once for both homogeneous sums. -/
private def denominatorPowers := Sparse.Powers.ofPolynomial source.denominator degree

/-- Adopt the exact stored first power spine without executing its recurrence again. -/
private def adoptedFirst := Sparse.Powers.ofValues source.first degree firstPowers.values firstPowers.values_eq

/-- The power adopter retains the complete same original materialized spine. -/
example : adoptedFirst.values = firstPowers.values := rfl

/-- Every retained bounded original power reads its same original finite sparse procedure. -/
example (index : Fin (degree + 1)) : adoptedFirst.values.get index = Sparse.pow source.first index.val :=
  adoptedFirst.get_eq index

/-- Adopt the same original three power tables into both actual homogeneous substitutions. -/
private def fromPowers := Composition.Guarded.ofPowers input source degree rfl
  firstPowers secondPowers denominatorPowers

/-- Supplied power caches preserve the exact original homogeneous numerator coefficient table. -/
example : fromPowers.numerator = input.numerator.homogeneousSubstitute
    source.first source.second source.denominator degree := fromPowers.numerator_eq

/-- Their retained original quotient still has the exact original source and outer domain. -/
example (environment : Fin 2 → Rational) : fromPowers.result.Defined environment ↔ fromPowers.Domain environment :=
  fromPowers.defined_iff environment

/-- Adopt those same supplied homogeneous and quotient caches with their original construction equations. -/
private def adopted := Composition.Guarded.ofCaches input source composed.degree composed.degree_eq
  composed.numerator composed.numerator_eq composed.denominator composed.denominator_eq
  composed.result composed.result_eq

/-- Adopting the retained quotient executes no second composition. -/
example : adopted.result = composed.result ∧ adopted.numerator = composed.numerator ∧
    adopted.denominator = composed.denominator := ⟨rfl, rfl, rfl⟩

/-- The actual formal coefficient identity holds with the original unreduced composition. -/
example : adopted.result.Identity (input.compose coordinates) := adopted.identity

/-- Every original environment retains exactly both coordinate guards and the actual outer denominator domain. -/
example (environment : Fin 2 → Rational) : adopted.result.Defined environment ↔
    source.Defined environment ∧ input.Defined (fun axis => (coordinates axis).eval environment) :=
  adopted.defined_iff environment

/-- Every admitted original environment reads the same nonlinear quotient through the retained result. -/
example (environment : Fin 2 → Rational) (domain : adopted.Domain environment) :
    adopted.result.eval environment = input.eval (fun axis => (coordinates axis).eval environment) :=
  adopted.eval environment domain

/-- The actual source point retains the first and second variable values separately. -/
private def point : Fin 2 → Rational := fun axis => if axis.val = 0 then 2 else 3

/-- Both source quotients and the actual original outer denominator admit this original point. -/
private theorem admitted : adopted.Domain point := by decide

/-- The genuine retained quotient reads nineteen over twenty-one at the original point. -/
example : adopted.result.eval point = 19 / 21 := by
  rewrite [adopted.eval point admitted]
  decide

/-- The retained nonlinear quotient has the actual original derivative chain at every admitted source point. -/
example (environment : Fin 2 → Rational) (domain : adopted.Domain environment) (direction : Fin 2) :
    (adopted.result.derivative direction).eval environment =
      (input.derivative 0).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 0).derivative direction).eval environment +
      (input.derivative 1).eval (fun axis => (coordinates axis).eval environment) *
        ((coordinates 1).derivative direction).eval environment := adopted.derivative_eval environment domain direction

/-- A constant outer expression shares the same source cache, including every unused source guard. -/
private def constant := Composition.Guarded.ofInput (RationalFunction.constant 7) source

/-- This actual original source point is a pole of the unused first coordinate. -/
private def pole : Fin 2 → Rational := fun axis => if axis.val = 0 then -1 else 0

/-- The guarded constant result excludes the actual unused original-coordinate pole. -/
example : ¬ constant.result.Defined pole := by
  intro defined
  have original := (constant.defined_iff pole).mp defined
  exact (by decide : ¬ source.Defined pole) original.1

/-- The original naive constant composition can omit that same source guard. -/
example : ((RationalFunction.constant 7 : RationalFunction 2).compose coordinates).Defined pole := by decide

/-- At every admitted source environment the guarded constant quotient still reads the original constant. -/
example (environment : Fin 2 → Rational) (defined : source.Defined environment) :
    constant.result.eval environment = 7 := by
  rewrite [constant.eval environment ⟨defined, RationalFunction.defined_constant _ _⟩]
  exact RationalFunction.eval_constant _ _

/-- The actual guarded constant quotient has zero genuine partials despite its retained varying source denominators. -/
example (environment : Fin 2 → Rational) (defined : source.Defined environment) (direction : Fin 2) :
    (constant.result.derivative direction).eval environment = 0 := by
  rewrite [constant.derivative_eval environment ⟨defined, RationalFunction.defined_constant _ _⟩ direction,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_constant,
    zero_mul, zero_mul]
  exact zero_add _

end Guarded

end TestPurelib.RationalFunctions.MultivariateComposition
