module

import Purelib.Curves.Legendre.Degeneration.Conic.Rotation
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Phase
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # An explicit rational twist map of the original conic annulus

The original squared radius determines a rational phase on four original
Waist.direction charts. Multiplication by that phase and its conjugate
preserves the exact conic product and both coordinate radii. The existing
1/64 parameter bound derives the proper radial interval internally; its two
boundary phases are exactly one. Conjugate rotation is an executable inverse.

This constructs an annulus automorphism on rational conic points. It does
not identify it with parameter monodromy, prove a Dehn homology formula,
transport cofactor/full-cubic Owners, glue a fixed collar to a complement,
or attach canonical cycles. Smoothing winding two is usable for the labelled
monodromy only after those independent realization certificates are built.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus

open Purelib.Data.Rat.Fraction
open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)

namespace Twist

/-- The admitted original parameter bound gives an explicit upper bound on the annulus inner squared radius. -/
theorem innerRadiusSq_le (site : Fin 2) (parameter : Canonical)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational)) :
    innerRadiusSq site parameter ≤ 1 / 1024 := by
  have gap := halfGap_normSq_le site parameter bound
  have squared := Order.Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg (halfGap site parameter)) gap 2
  unfold innerRadiusSq
  apply (Fraction.Order.Field.div_le_iff_pos outerRadiusSq_pos).mpr
  calc
    _ = Norm.Basic.normSq (halfGap site parameter) ^ 2 := by
      unfold smoothing
      rewrite [pow_two, Norm.Basic.normSq_mul]
      ring1
    _ ≤ (1 / 256 : Fraction.Rational) ^ 2 := squared
    _ = (1 / 1024 : Fraction.Rational) * outerRadiusSq := by decide +kernel

/-- The SAME admitted parameter bound derives a strictly proper original radial interval. -/
theorem proper (site : Fin 2) (parameter : Canonical)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational)) :
    innerRadiusSq site parameter < outerRadiusSq :=
  (innerRadiusSq_le site parameter bound).trans_lt (by decide +kernel)

/-- Normalize the actual original first-coordinate squared radius in the SAME original radial interval. -/
@[expose] def radialParameter (site : Fin 2) (parameter coordinate : Canonical) : Fraction.Rational :=
  (Norm.Basic.normSq coordinate - innerRadiusSq site parameter) /
    (outerRadiusSq - innerRadiusSq site parameter)

/-- Every admitted original annulus point has an actual unit-interval radial parameter; width is derived internally. -/
theorem radialParameter_inside {site : Fin 2} {parameter coordinate : Canonical}
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Fraction.Rational))
    (inside : Contains site parameter coordinate) :
    0 ≤ radialParameter site parameter coordinate ∧ radialParameter site parameter coordinate ≤ 1 :=
  Fraction.Order.Field.fraction_inside (proper site parameter bound) inside

/-- Exact preservation of the actual squared radius preserves the whole original phase selection. -/
theorem phase_eq_of_radius {site : Fin 2} {parameter first last : Canonical}
    (same : Norm.Basic.normSq first = Norm.Basic.normSq last) :
    phase (radialParameter site parameter first) = phase (radialParameter site parameter last) := by
  unfold radialParameter
  rewrite [same]
  rfl

/-- The same original inner-boundary squared radius has exactly zero normalized radial parameter. -/
theorem radialParameter_inner {site : Fin 2} {parameter coordinate : Canonical}
    (boundary : Norm.Basic.normSq coordinate = innerRadiusSq site parameter) :
    radialParameter site parameter coordinate = 0 := by
  unfold radialParameter
  rewrite [boundary]
  have zero : innerRadiusSq site parameter - innerRadiusSq site parameter = 0 := by ring1
  rewrite [zero]
  exact Fraction.Field.zero_div_direct _

/-- The actual outer boundary has exactly unit radial parameter whenever the annulus has positive width. -/
theorem radialParameter_outer {site : Fin 2} {parameter coordinate : Canonical}
    (proper : innerRadiusSq site parameter < outerRadiusSq)
    (boundary : Norm.Basic.normSq coordinate = outerRadiusSq) : radialParameter site parameter coordinate = 1 := by
  unfold radialParameter
  rewrite [boundary]
  exact (Fraction.Field.div_eq_mul_inv_direct _ _).trans
    (Fraction.Field.mul_inv_cancel _ ((Order.Arithmetic.sub_pos_direct proper).ne'))

end Twist

/-- Apply the actual radius-dependent rational phase to the SAME original product-conic Point.

The selected certified phase executes once. Its unit norm proves preservation
of the original conic equation. Both original coordinate radii remain exact,
so conjugate rotation can later use the identical phase without reconstruction
of any curve, root, sheet, transport or matrix owner.
-/
def annularTwist {site : Fin 2} {parameter : Canonical} (point : Point site parameter) : Point site parameter :=
  let phase := Twist.phase (Twist.radialParameter site parameter point.plus)
  point.rotate phase.value phase.unit

/-- Undo the same original radius-dependent phase by its conjugate, using the unchanged squared-radius selector. -/
def annularTwistInverse {site : Fin 2} {parameter : Canonical} (point : Point site parameter) : Point site parameter :=
  let phase := Twist.phase (Twist.radialParameter site parameter point.plus)
  point.rotate (Basic.conj phase.value) ((Norm.Basic.normSq_conj phase.value).trans phase.unit)

/-- Read the actual original first coordinate multiplied by its selected rational phase. -/
theorem annularTwist_plus {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    (annularTwist point).plus = point.plus * (Twist.phase (Twist.radialParameter site parameter point.plus)).value := by
  unfold annularTwist
  exact Point.rotate_plus _ _ _

/-- Read the original second coordinate multiplied by the conjugate of that SAME selected phase. -/
theorem annularTwist_minus {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    (annularTwist point).minus =
      point.minus * Basic.conj (Twist.phase (Twist.radialParameter site parameter point.plus)).value := by
  unfold annularTwist
  exact Point.rotate_minus _ _ _

/-- The actual annular twist preserves the first original conic coordinate's exact squared radius. -/
theorem annularTwist_plus_normSq {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Norm.Basic.normSq (annularTwist point).plus = Norm.Basic.normSq point.plus := by
  unfold annularTwist
  exact Point.rotate_plus_normSq _ _ _

/-- The same twist preserves the second original conic coordinate's exact squared radius. -/
theorem annularTwist_minus_normSq {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Norm.Basic.normSq (annularTwist point).minus = Norm.Basic.normSq point.minus := by
  unfold annularTwist
  exact Point.rotate_minus_normSq _ _ _

/-- Conjugate inverse rotation preserves that same original first-coordinate squared radius. -/
theorem annularTwistInverse_plus_normSq {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Norm.Basic.normSq (annularTwistInverse point).plus = Norm.Basic.normSq point.plus := by
  unfold annularTwistInverse
  exact Point.rotate_plus_normSq _ _ _

/-- The explicit inverse also preserves the second original conic coordinate's exact squared radius. -/
theorem annularTwistInverse_minus_normSq {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Norm.Basic.normSq (annularTwistInverse point).minus = Norm.Basic.normSq point.minus := by
  unfold annularTwistInverse
  exact Point.rotate_minus_normSq _ _ _

/-- Read the actual conjugate phase in the original inverse twist's first coordinate. -/
theorem annularTwistInverse_plus {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    (annularTwistInverse point).plus =
      point.plus * Basic.conj (Twist.phase (Twist.radialParameter site parameter point.plus)).value := by
  unfold annularTwistInverse
  exact Point.rotate_plus _ _ _

/-- Read the original phase in that same inverse twist's second coordinate. -/
theorem annularTwistInverse_minus {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    (annularTwistInverse point).minus =
      point.minus * (Twist.phase (Twist.radialParameter site parameter point.plus)).value := by
  unfold annularTwistInverse
  rewrite [Point.rotate_minus, Basic.conj_conj]
  rfl

/-- The original inverse twist retains the identical normalized radius used to select its phase. -/
theorem annularTwistInverse_radialParameter {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Twist.radialParameter site parameter (annularTwistInverse point).plus =
      Twist.radialParameter site parameter point.plus := by
  unfold Twist.radialParameter
  rewrite [annularTwistInverse_plus_normSq]
  rfl

/-- The identical original annulus predicate is preserved by the actual twist, without a replacement radial owner. -/
theorem annularTwist_contains {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (inside : Contains site parameter point.plus) : Contains site parameter (annularTwist point).plus :=
  Eq.mpr (congrArg (fun radius : Fraction.Rational =>
    innerRadiusSq site parameter ≤ radius ∧ radius ≤ outerRadiusSq) (annularTwist_plus_normSq point)) inside

/-- The same original annulus predicate is preserved by the explicit conjugate inverse. -/
theorem annularTwistInverse_contains {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (inside : Contains site parameter point.plus) : Contains site parameter (annularTwistInverse point).plus :=
  Eq.mpr (congrArg (fun radius : Fraction.Rational =>
    innerRadiusSq site parameter ≤ radius ∧ radius ≤ outerRadiusSq) (annularTwistInverse_plus_normSq point)) inside

/-- The actual twist retains exactly the SAME radial parameter used to select its original phase. -/
theorem annularTwist_radialParameter {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    Twist.radialParameter site parameter (annularTwist point).plus =
      Twist.radialParameter site parameter point.plus := by
  unfold Twist.radialParameter
  rewrite [annularTwist_plus_normSq]
  rfl

/-- Conjugate phase rotation undoes the actual twist on the complete original Point. -/
theorem annularTwistInverse_twist {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    annularTwistInverse (annularTwist point) = point := by
  have phases := Twist.phase_eq_of_radius (site := site) (parameter := parameter) (annularTwist_plus_normSq point)
  have rotated := congrArg (fun phase : UnitVertex =>
    (annularTwist point).rotate (Basic.conj phase.value) ((Norm.Basic.normSq_conj phase.value).trans phase.unit))
    phases
  exact rotated.trans (Point.rotate_conj point
    (Twist.phase (Twist.radialParameter site parameter point.plus)).value
    (Twist.phase (Twist.radialParameter site parameter point.plus)).unit)

/-- The actual twist undoes its conjugate inverse on the SAME complete original Point. -/
theorem annularTwist_twistInverse {site : Fin 2} {parameter : Canonical} (point : Point site parameter) :
    annularTwist (annularTwistInverse point) = point := by
  have phases := Twist.phase_eq_of_radius (site := site) (parameter := parameter)
    (annularTwistInverse_plus_normSq point)
  have rotated := congrArg (fun phase : UnitVertex => (annularTwistInverse point).rotate phase.value phase.unit) phases
  exact rotated.trans (Point.conj_rotate point
    (Twist.phase (Twist.radialParameter site parameter point.plus)).value
    (Twist.phase (Twist.radialParameter site parameter point.plus)).unit)

/-- The actual whole conic Point on the inner original annulus boundary is fixed exactly. -/
theorem annularTwist_inner {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (boundary : Norm.Basic.normSq point.plus = innerRadiusSq site parameter) : annularTwist point = point := by
  have phaseOne : (Twist.phase (Twist.radialParameter site parameter point.plus)).value = 1 :=
    (congrArg (fun time => (Twist.phase time).value) (Twist.radialParameter_inner boundary)).trans
      Twist.phase_zero_value
  unfold annularTwist
  exact Point.rotate_eq_of_one _ _ _ phaseOne

/-- Positive annulus width gives exact fixation of the whole original outer-boundary Point. -/
theorem annularTwist_outer {site : Fin 2} {parameter : Canonical} (point : Point site parameter)
    (proper : innerRadiusSq site parameter < outerRadiusSq)
    (boundary : Norm.Basic.normSq point.plus = outerRadiusSq) : annularTwist point = point := by
  have phaseOne : (Twist.phase (Twist.radialParameter site parameter point.plus)).value = 1 :=
    (congrArg (fun time => (Twist.phase time).value) (Twist.radialParameter_outer proper boundary)).trans
      Twist.phase_one_value
  unfold annularTwist
  exact Point.rotate_eq_of_one _ _ _ phaseOne

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus

end
