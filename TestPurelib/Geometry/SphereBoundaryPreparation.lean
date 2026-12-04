module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent

/-!
# Actual stored quarter-boundary cache adoption

The four dependent entries retain original coefficient, differential, path
and supplied comparison owners. The actual kernel pullback follows from the
original circle differentials, while each comparison and its independently
computed winding remain supplied data.
-/

namespace TestPurelib.Geometry.SphereBoundaryPreparation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane

/-- The supplied original curve coefficient bank retains all twelve actual boundary entries. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- The same four original arc derivative caches are constructed once in their existing dependent-vector spine. -/
private def differentials : Sector.Boundaries.Differentials boundaries :=
  Sector.Boundaries.Differentials.ofCurves boundaries

/-- Each original preparation adopts its same supplied derivative cache and stores the cleared path once. -/
private def preparations : Sector.Boundaries.Preparations boundaries :=
  Sector.Boundaries.Preparations.ofDifferentials differentials

/-- Every retained preparation uses the exact original supplied differential entry. -/
example (index : Quadrant) : (preparations.get index).differential = differentials.get index :=
  Sector.Boundaries.Preparations.ofDifferentials_differential differentials index

/-- Its actual original point is exactly the same stored coefficient-bank point. -/
example (index : Quadrant) (time : Rational) :
    (⟨((preparations.get index).position 1 time).re,
      ((preparations.get index).position 1 time).im⟩ : Point Rational) = boundaries.point index 1 time :=
  preparations.position_eq index time

/-- The prepared original quarter point remains in the same actual closed sector on the retained interval. -/
example (index : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Contains index (⟨((preparations.get index).position 1 time).re,
      ((preparations.get index).position 1 time).im⟩ : Point Rational) :=
  preparations.position_contains index time lower upper

/-- The actual original prepared arc has the true circle-kernel pullback on any supplied interval. -/
example (index : Quadrant) (interval : Interval.Bounds) :
    Turning.Pullback (preparations.get index) Circle.kernel 1 interval :=
  boundaries.pullback index (preparations.get index) interval

/-- The actual original prepared turning differential reads two at its original initial parameter. -/
example (index : Quadrant) (interval : Interval.Bounds) (inside : interval.Contains 0) :
    Turn.Differential.eta ((preparations.get index).position 1 0) ((preparations.get index).tangent 1 0) = 2 := by
  have identity := (boundaries.pullback index (preparations.get index) interval).identity 0 inside
  rewrite [Circle.kernel_eval] at identity
  have value := congrArg Canonical.re identity
  change 2 / (1 + (0 : Rational) ^ 2) = _ at value
  have reading : (2 : Rational) / (1 + (0 : Rational) ^ 2) = 2 := by decide
  exact value.symm.trans reading

/-- The same actual original prepared turning differential reads one at its original terminal parameter. -/
example (index : Quadrant) (interval : Interval.Bounds) (inside : interval.Contains 1) :
    Turn.Differential.eta ((preparations.get index).position 1 1) ((preparations.get index).tangent 1 1) = 1 := by
  have identity := (boundaries.pullback index (preparations.get index) interval).identity 1 inside
  rewrite [Circle.kernel_eval] at identity
  have value := congrArg Canonical.re identity
  change 2 / (1 + (1 : Rational) ^ 2) = _ at value
  have reading : (2 : Rational) / (1 + (1 : Rational) ^ 2) = 1 := by decide
  exact value.symm.trans reading

/-- Each original prepared quarter position has its actual same unit-axis endpoints. -/
example (index : Quadrant) :
    (⟨((preparations.get index).position 1 0).re, ((preparations.get index).position 1 0).im⟩ : Point Rational) =
      Quadrant.axis index ∧
    (⟨((preparations.get index).position 1 1).re, ((preparations.get index).position 1 1).im⟩ : Point Rational) =
      Quadrant.axis (Quadrant.next index) := by
  rewrite [preparations.position_eq, preparations.position_eq]
  exact boundaries.arc_endpoints index

/-- Adopting original comparisons retains their complete same stored records and all geometric caches. -/
example (comparisons : Sector.Boundaries.Comparisons preparations) (index : Quadrant) :
    ((Sector.Boundaries.Reductions.ofComparisons comparisons).get index).val = comparisons.get index :=
  Sector.Boundaries.Reductions.ofComparisons_comparison comparisons index

/-- The retained reduction reads the same independently supplied original lifted traversal. -/
example (comparisons : Sector.Boundaries.Comparisons preparations) (index : Quadrant) :
    ((Sector.Boundaries.Reductions.ofComparisons comparisons).get index).turn =
      (comparisons.get index).traversal.turn := by
  change ((Sector.Boundaries.Reductions.ofComparisons comparisons).get index).val.traversal.turn = _
  rewrite [Sector.Boundaries.Reductions.ofComparisons_comparison]
  rfl

/-- The original reduction retains its actual same-interval kernel differential identity. -/
example (comparisons : Sector.Boundaries.Comparisons preparations) (index : Quadrant) (time : Rational)
    (inside : (comparisons.get index).interval.Contains time) :
    Circle.kernel.eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate time) =
      Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
        (Turn.Differential.eta ((preparations.get index).position 1 time) ((preparations.get index).tangent 1 time)) :=
  (boundaries.pullback index (preparations.get index) (comparisons.get index).interval).identity time inside

end TestPurelib.Geometry.SphereBoundaryPreparation
