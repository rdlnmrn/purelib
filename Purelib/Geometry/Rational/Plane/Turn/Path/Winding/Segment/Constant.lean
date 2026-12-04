module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Tactic.Ring

/-! # The original finite crossing count of a positively rescaled constant ray -/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- The original scan of a positively rescaled fixed nonzero ray has zero signed crossings.

The reference constant segment has the same actual unit interval. Positive
scaling preserves exact raw and cut readings, even at an axial direction.
-/
public theorem crossings_of_scaled_constant {edge : PolynomialEdge}
    (target : Comparison edge 1) (normal : Canonical) (nonzero : normal ≠ 0)
    (unit : target.interval.lower = 0 ∧ target.interval.upper = 1)
    (factor : Rational → Rational)
    (positive : ∀ time, target.interval.Contains time → 0 < factor time)
    (actual : ∀ time, target.interval.Contains time →
      Path.value edge 1 time = Pair.scale (factor time) ⟨normal.re, normal.im⟩) :
    target.traversal.crossings = 0 := by
  let pair : Pair Rational 1 := ⟨normal.re, normal.im⟩
  let constant := raySegment pair pair
  have real (time : Rational) : constant.realPart.eval time = normal.re := by
    unfold constant raySegment
    rw [coordinate_real]
    change normal.re + time * (normal.re - normal.re) = normal.re
    ring1
  have imaginary (time : Rational) : constant.imagPart.eval time = normal.im := by
    unfold constant raySegment
    rw [coordinate_imaginary]
    change normal.im + time * (normal.im - normal.im) = normal.im
    ring1
  have endpoints : constant.start = 0 ∧ constant.stop = 1 := coordinate_parameters normal normal
  let reference := ofConstant (parameter := 1) constant (by decide +kernel) normal real imaginary
    endpoints.1 endpoints.2 nonzero
  have begin : reference.interval.lower = 0 := reference.start_eq.trans endpoints.1
  have finish : reference.interval.upper = 1 := reference.stop_eq.trans endpoints.2
  have same : target.interval = reference.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨unit.1.trans begin.symm, unit.2.trans finish.symm⟩
  have proper : reference.interval.lower < reference.interval.upper := by
    rw [begin, finish]
    decide +kernel
  have value (time : Rational) : Path.value constant 1 time = pair := by
    rw [Path.value, real, imaginary]
  have retained (time : Rational) (inside : reference.interval.Contains time) :
      Path.value edge 1 time = Pair.scale (factor time)
        ⟨1 * (Path.value constant 1 time).re + 0 * (Path.value constant 1 time).im,
          1 * (Path.value constant 1 time).im⟩ := by
    rw [value, actual time (same.symm ▸ inside)]
    apply Pair.ext <;> dsimp only [Pair.scale, pair] <;> ring1
  have preserved := (reference.positive_triangular_readings target same proper (fun _ => 1) (fun _ => 0)
    (fun _ => 1) factor 1 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ _ => by decide +kernel) (fun time inside => positive time (same.symm ▸ inside)) retained).1
  exact preserved.trans (reference.traversal.crossings_of_constant
    (fun first last _ _ => (value first).trans (value last).symm))

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
