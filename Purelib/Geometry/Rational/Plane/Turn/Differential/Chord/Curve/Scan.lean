module

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Independent analytic scans of the same exact affine ray chord -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {first last : Pair Rational 1}
variable (saved : Prepared (chordCurve first last) 0 1)
variable (original : Comparison (Comparison.raySegment first last) 1)

/-- The actual prepared curve and original affine scan have exactly the same unit parameter bounds. -/
private theorem unit_eq (interval : Bounds) (lower : interval.lower = 0) (upper : interval.upper = 1) :
    interval = ⟨0, 1, by decide +kernel⟩ := by
  rcases interval with ⟨first, last, valid⟩
  change first = 0 at lower
  change last = 1 at upper
  subst first
  subst last
  rfl

/-- The original affine comparison's unit clock is unchanged. -/
private theorem originalUnit : original.interval = ⟨0, 1, by decide +kernel⟩ :=
  unit_eq original.interval (original.start_eq.trans (Comparison.raySegment_unit first last).1)
    (original.stop_eq.trans (Comparison.raySegment_unit first last).2)

/-- Exact coordinate equality transports an original pair clearance without changing its retained floor. -/
private def clearance_of_values {source target : PolynomialEdge} {first last : Bounds}
    (same : last = first) (known : Certificate source.realPart source.imagPart first)
    (reads : ∀ time, Path.value target 1 time = Path.value source 1 time) :
    Certificate target.realPart target.imagPart last :=
  ⟨known.bound, known.positive, fun time inside =>
    (known.lower time (same ▸ inside)).trans_eq
      ((congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2) (reads time)).symm)⟩

/-- Adopt the genuine affine clearance on the denominator-cleared original unit curve.

The original scan supplies positive whole-interval clearance. Both
polynomial coordinates read the actual affine ray path on this same unit
clock, so the analytic scanner uses the original geometry throughout.
-/
public def chordCurveFromScan : Comparison saved.edge 1 := by
  have proper : saved.edge.start < saved.edge.stop := by
    rw [saved.edge_start, saved.edge_stop]
    decide +kernel
  let interval : Bounds := ⟨saved.edge.start, saved.edge.stop, proper.le⟩
  have same : interval = original.interval :=
    (unit_eq interval saved.edge_start saved.edge_stop).trans (originalUnit original).symm
  let clearance := clearance_of_values same original.retained_clearance
    (chordCurve_edge_value first last saved)
  exact Comparison.scan saved.edge (by decide +kernel) proper clearance

/-- Scans of the same cleared affine curve retain the original directions and turn. -/
private theorem original_readback (current : Comparison saved.edge 1) :
    current.traversal.initial.direction = original.traversal.initial.direction ∧
    current.traversal.terminal.direction = original.traversal.terminal.direction ∧
    current.traversal.turn = original.traversal.turn := by
  have currentUnit : current.interval = ⟨0, 1, by decide +kernel⟩ := unit_eq current.interval
    (current.start_eq.trans saved.edge_start) (current.stop_eq.trans saved.edge_stop)
  have same := (originalUnit original).trans currentUnit.symm
  have positive (time : Rational) (_ : original.interval.Contains time) :
      0 < (fun _ : Rational => (1 : Rational)) time := (show (0 : Rational) < 1 by decide +kernel)
  have observed (time : Rational) (_ : original.interval.Contains time) :
      Path.value saved.edge 1 time = Pair.scale 1 (Path.value (Comparison.raySegment first last) 1 time) :=
    (chordCurve_edge_value first last saved time).trans (Pair.scale_one _).symm
  have ends := original.directions_eq_of_positive_scale current same (fun _ => 1) positive observed
  exact ⟨ends.1, ends.2, original.turn_eq_of_positive_scale current same (fun _ => 1) positive observed⟩

/-- The affine scan transport preserves both exact directions and the original signed lifted turn. -/
public theorem chordCurveFromScan_readback :
    let current := chordCurveFromScan saved original
    current.traversal.initial.direction = original.traversal.initial.direction ∧
    current.traversal.terminal.direction = original.traversal.terminal.direction ∧
    current.traversal.turn = original.traversal.turn :=
  original_readback saved original (chordCurveFromScan saved original)

variable (imaginary : Bool) (pivot : Rational)
variable (initial : 0 < pivot * (if imaginary then first.im else first.re))
variable (terminal : 0 < pivot * (if imaginary then last.im else last.re))

/-- The same actual strict pivot supplies the independently prepared exact chord curve scan. -/
public def chordCurveScan : Comparison saved.edge 1 :=
  let a := if imaginary then first.im else first.re
  let b := if imaginary then last.im else last.re
  have aNonzero : a ≠ 0 := fun zero => initial.not_ge
    ((congrArg (pivot * ·) zero).trans (mul_zero pivot)).le
  have bNonzero : b ≠ 0 := fun zero => terminal.not_ge
    ((congrArg (pivot * ·) zero).trans (mul_zero pivot)).le
  let floor := min (a ^ 2) (b ^ 2)
  have floorPositive := Basic.lt_min (Arithmetic.exact_rational_sq_pos aNonzero)
    (Arithmetic.exact_rational_sq_pos bNonzero)
  have same : 0 < a * b := Purelib.Data.Rat.Sign.Products.product_pos_of_two_same
    (initial.trans_eq (mul_comm _ _)) (terminal.trans_eq (mul_comm _ _))
  let start : Canonical := ⟨first.re, first.im⟩
  let finish : Canonical := ⟨last.re, last.im⟩
  Comparison.ofAffinePivot saved.edge (by decide +kernel) start finish
    (Line.segment_edge_real start finish saved) (Line.segment_edge_imaginary start finish saved)
    saved.edge_start saved.edge_stop imaginary floor floorPositive
    (Basic.min_le_left _ _) (Basic.min_le_right _ _) same.le

/-- The actual analytic and geometric affine scans have the same directions and exact signed lifted displacement. -/
public theorem chordCurveScan_readback :
    let current := chordCurveScan saved imaginary pivot initial terminal
    current.traversal.initial.direction = original.traversal.initial.direction ∧
    current.traversal.terminal.direction = original.traversal.terminal.direction ∧
    current.traversal.turn = original.traversal.turn :=
  original_readback saved original (chordCurveScan saved imaginary pivot initial terminal)

end Purelib.Geometry.Rational.Plane.Turn.Differential
