module

import Purelib.Geometry.Plane.Point.RationalMap.Curve.PreparedTurning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic

/-!
# Prepared rotation tables

An original nonconstant unit-circle preparation supplies both horizontal
expression tables and its retained differential caches.
-/

namespace TestPurelib.Geometry.PreparedTurningTables

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open RationalCurve.Turning (Prepared)

/-- The original nonconstant unit-circle rotation and its retained differential. -/
private def rotation := Circle.circle 1

/-- Prepare the original rotation once on its original unit parameter interval. -/
private def prepared := Prepared.ofCurve rotation 0 1

/-- The tables belong to the same prepared rational map. -/
private def tables := prepared.expressionTables

/-- The retained original rotation has distinct endpoint values. -/
theorem rotation_nonconstant : rotation.point 0 ≠ rotation.point 1 := by
  change (Circle.circle 1).point 0 ≠ (Circle.circle 1).point 1
  rw [Circle.circle_point_zero, Circle.circle_point_one]
  decide

/-- Both coordinate values and the shared denominator adopt the original tables. -/
theorem original_values :
    tables.1.numerator.value = Prepared.gaussianTable prepared.edge.realPart ∧
    tables.2.numerator.value = Prepared.gaussianTable prepared.edge.imagPart ∧
    tables.1.denominator.value = Prepared.gaussianTable (Coordinates.denominatorNormSq rotation) ∧
    tables.2.denominator.value = Prepared.gaussianTable (Coordinates.denominatorNormSq rotation) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both derivatives and the shared denominator derivative adopt the original differential caches. -/
theorem original_derivatives :
    tables.1.numerator.derivative = Prepared.gaussianTable prepared.realDerivativeTable ∧
    tables.2.numerator.derivative = Prepared.gaussianTable prepared.imaginaryDerivativeTable ∧
    tables.1.denominator.derivative = Prepared.gaussianTable prepared.denominatorDerivativeTable ∧
    tables.2.denominator.derivative = Prepared.gaussianTable prepared.denominatorDerivativeTable :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The original coordinate tables and their derivatives have exact values at the initial parameter. -/
theorem initial_readbacks :
    tables.1.numerator.value.eval (0 : Canonical) = 1 ∧
    tables.2.numerator.value.eval (0 : Canonical) = 0 ∧
    tables.1.denominator.value.eval (0 : Canonical) = 1 ∧
    tables.1.numerator.derivative.eval (0 : Canonical) = 0 ∧
    tables.2.numerator.derivative.eval (0 : Canonical) = 2 ∧
    tables.1.denominator.derivative.eval (0 : Canonical) = 0 := by
  decide

/-- The original coordinate tables and their derivatives have exact values at the final parameter. -/
theorem final_readbacks :
    tables.1.numerator.value.eval (1 : Canonical) = 0 ∧
    tables.2.numerator.value.eval (1 : Canonical) = 4 ∧
    tables.1.denominator.value.eval (1 : Canonical) = 4 ∧
    tables.1.numerator.derivative.eval (1 : Canonical) = -4 ∧
    tables.2.numerator.derivative.eval (1 : Canonical) = 8 ∧
    tables.1.denominator.derivative.eval (1 : Canonical) = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end TestPurelib.Geometry.PreparedTurningTables
