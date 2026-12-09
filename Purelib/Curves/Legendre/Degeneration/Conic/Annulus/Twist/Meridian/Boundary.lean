module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Transport
public import Purelib.Data.Rat.Interval.Unit.Clamp
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Fixed-LARGE transport over the actual labelled conic meridian

The increasing source radius remains the original annular selector. The
new map assigns the squared radial phase to minus and the complementary
loop/conjugate phase to plus. It fixes the LARGE coordinate on each end,
while retaining exactly the original site-centred parameter loop and its
squared smoothing action. Its endpoint is the inverse of the existing
coordinate twist squared. Clipping the same selector extends it over the
conic ends. These exact Point maps construct no full-cubic OwnerTrace,
rooted Legendre-complement gluing or oriented transverse-arc certificate.
The inverse coordinate twist is not identified with a positive matrix
transvection or with the original parameter transport on canonical cycles.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)

variable {site : Fin 2} {parameter : Canonical}

/-- Apply the fixed-LARGE coordinate formula at one supplied scalar profile value. -/
private def largeAt (time height : Rational) (point : Point site parameter) :
    Point site (parameterAt site parameter time) :=
  let loop := Twist.phase time
  let radial := Twist.phase (time * height)
  { plus := loop.value ^ 2 * Basic.conj radial.value ^ 2 * point.plus
    minus := radial.value ^ 2 * point.minus
    equation := by
      calc
        _ = loop.value ^ 2 * (radial.value ^ 2 * Basic.conj radial.value ^ 2) *
            (point.plus * point.minus) := by ring1
        _ = loop.value ^ 2 * smoothing site parameter := by
          rewrite [square_product, point.equation]
          ring1
        _ = smoothing site (parameterAt site parameter time) := (smoothing_at site parameter time).symm }

/-- Invert that same scalar-profile formula on the actual target conic. -/
private def inverseAt (time height : Rational) (point : Point site (parameterAt site parameter time)) :
    Point site parameter :=
  let loop := Twist.phase time
  let radial := Twist.phase (time * height)
  { plus := Basic.conj loop.value ^ 2 * radial.value ^ 2 * point.plus
    minus := Basic.conj radial.value ^ 2 * point.minus
    equation := by
      calc
        _ = Basic.conj loop.value ^ 2 * (radial.value ^ 2 * Basic.conj radial.value ^ 2) *
            (point.plus * point.minus) := by ring1
        _ = Basic.conj loop.value ^ 2 * smoothing site (parameterAt site parameter time) := by
          rewrite [square_product, point.equation]
          ring1
        _ = Basic.conj loop.value ^ 2 * (loop.value ^ 2 * smoothing site parameter) :=
          congrArg (fun value : Canonical => Basic.conj loop.value ^ 2 * value) (smoothing_at site parameter time)
        _ = (loop.value ^ 2 * Basic.conj loop.value ^ 2) * smoothing site parameter := by ring1
        _ = smoothing site parameter := by rewrite [square_product]; ring1 }

/-- Read the shared scalar worker's exact first coordinate. -/
private theorem largeAt_plus (time height : Rational) (point : Point site parameter) :
    (largeAt time height point).plus = (Twist.phase time).value ^ 2 *
      Basic.conj (Twist.phase (time * height)).value ^ 2 * point.plus := by unfold largeAt; rfl

/-- Read its exact independent second coordinate. -/
private theorem largeAt_minus (time height : Rational) (point : Point site parameter) :
    (largeAt time height point).minus = (Twist.phase (time * height)).value ^ 2 * point.minus := by
  unfold largeAt
  rfl

/-- Read the shared inverse worker's exact first coordinate. -/
private theorem inverseAt_plus (time height : Rational) (point : Point site (parameterAt site parameter time)) :
    (inverseAt time height point).plus = Basic.conj (Twist.phase time).value ^ 2 *
      (Twist.phase (time * height)).value ^ 2 * point.plus := by unfold inverseAt; rfl

/-- Read its exact independent second coordinate. -/
private theorem inverseAt_minus (time height : Rational) (point : Point site (parameterAt site parameter time)) :
    (inverseAt time height point).minus =
      Basic.conj (Twist.phase (time * height)).value ^ 2 * point.minus := by unfold inverseAt; rfl

/-- Both original squared radii are unchanged by the shared forward worker. -/
private theorem largeAt_norms (time height : Rational) (point : Point site parameter) :
    Norm.Basic.normSq (largeAt time height point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (largeAt time height point).minus = Norm.Basic.normSq point.minus := by
  constructor
  · rewrite [largeAt_plus, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul,
      phase_square_norm, conjugate_square_norm]
    ring1
  · rewrite [largeAt_minus, Norm.Basic.normSq_mul, phase_square_norm]
    exact Fraction.Field.one_mul _

/-- Both original target radii are unchanged by the shared inverse worker. -/
private theorem inverseAt_norms (time height : Rational) (point : Point site (parameterAt site parameter time)) :
    Norm.Basic.normSq (inverseAt time height point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (inverseAt time height point).minus = Norm.Basic.normSq point.minus := by
  constructor
  · rewrite [inverseAt_plus, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul,
      conjugate_square_norm, phase_square_norm]
    ring1
  · rewrite [inverseAt_minus, Norm.Basic.normSq_mul, conjugate_square_norm]
    exact Fraction.Field.one_mul _

/-- The scalar inverse undoes the scalar forward map on the whole original conic Point. -/
private theorem inverseAt_largeAt (time height : Rational) (point : Point site parameter) :
    inverseAt time height (largeAt time height point) = point := by
  let loop := Twist.phase time
  let radial := Twist.phase (time * height)
  apply Point.coordinates_eq
  · rewrite [inverseAt_plus, largeAt_plus]
    change Basic.conj loop.value ^ 2 * radial.value ^ 2 *
      (loop.value ^ 2 * Basic.conj radial.value ^ 2 * point.plus) = point.plus
    calc
      _ = (loop.value ^ 2 * Basic.conj loop.value ^ 2) *
          (radial.value ^ 2 * Basic.conj radial.value ^ 2) * point.plus := by ring1
      _ = point.plus := by rewrite [square_product loop, square_product radial]; ring1
  · rewrite [inverseAt_minus, largeAt_minus]
    change Basic.conj radial.value ^ 2 * (radial.value ^ 2 * point.minus) = point.minus
    calc
      _ = (radial.value ^ 2 * Basic.conj radial.value ^ 2) * point.minus := by ring1
      _ = point.minus := by rewrite [square_product]; ring1

/-- The scalar forward map undoes its inverse on the whole actual target conic Point. -/
private theorem largeAt_inverseAt (time height : Rational) (point : Point site (parameterAt site parameter time)) :
    largeAt time height (inverseAt time height point) = point := by
  let loop := Twist.phase time
  let radial := Twist.phase (time * height)
  apply Point.coordinates_eq
  · rewrite [largeAt_plus, inverseAt_plus]
    change loop.value ^ 2 * Basic.conj radial.value ^ 2 *
      (Basic.conj loop.value ^ 2 * radial.value ^ 2 * point.plus) = point.plus
    calc
      _ = (loop.value ^ 2 * Basic.conj loop.value ^ 2) *
          (radial.value ^ 2 * Basic.conj radial.value ^ 2) * point.plus := by ring1
      _ = point.plus := by rewrite [square_product loop, square_product radial]; ring1
  · rewrite [largeAt_minus, inverseAt_minus]
    change radial.value ^ 2 * (Basic.conj radial.value ^ 2 * point.minus) = point.minus
    calc
      _ = (radial.value ^ 2 * Basic.conj radial.value ^ 2) * point.minus := by ring1
      _ = point.minus := by rewrite [square_product]; ring1

/-- The shared scalar-height worker starts at the whole original Point. -/
private theorem largeAt_zero (height : Rational) (point : Point site parameter) :
    (largeAt 0 height point).castParameter (parameter_zero site parameter) = point := by
  apply Point.coordinates_eq
  · rewrite [Point.castParameter_plus, largeAt_plus, Fraction.Field.zero_mul_direct, Twist.phase_zero_value]
    have conjugate : Basic.conj (1 : Canonical) = 1 := by decide +kernel
    rewrite [conjugate]
    ring1
  · rewrite [Point.castParameter_minus, largeAt_minus,
      Fraction.Field.zero_mul_direct, Twist.phase_zero_value]
    ring1

/-- The fixed-LARGE conic transport uses the SAME increasing selector and original counterclockwise parameter loop. -/
def largeTransport (time : Rational) (point : Point site parameter) : Point site (parameterAt site parameter time) :=
  largeAt time (Twist.radialParameter site parameter point.plus) point

/-- Its executable inverse evaluates that SAME selector on the supplied actual target radius. -/
def largeInverse (time : Rational) (point : Point site (parameterAt site parameter time)) : Point site parameter :=
  inverseAt time (Twist.radialParameter site (parameterAt site parameter time) point.plus) point

/-- The first fixed-LARGE coordinate retains the exact loop/conjugate radial factors. -/
theorem largeTransport_plus (time : Rational) (point : Point site parameter) :
    (largeTransport time point).plus = (Twist.phase time).value ^ 2 *
      Basic.conj (Twist.phase (time * Twist.radialParameter site parameter point.plus)).value ^ 2 * point.plus :=
  largeAt_plus time _ point

/-- The second coordinate retains the actual squared radial phase. -/
theorem largeTransport_minus (time : Rational) (point : Point site parameter) :
    (largeTransport time point).minus =
      (Twist.phase (time * Twist.radialParameter site parameter point.plus)).value ^ 2 * point.minus :=
  largeAt_minus time _ point

/-- The first inverse coordinate retains the conjugate loop and actual target radial phase. -/
theorem largeInverse_plus (time : Rational) (point : Point site (parameterAt site parameter time)) :
    (largeInverse time point).plus = Basic.conj (Twist.phase time).value ^ 2 *
      (Twist.phase (time * Twist.radialParameter site (parameterAt site parameter time) point.plus)).value ^ 2 *
        point.plus := inverseAt_plus time _ point

/-- The second inverse coordinate retains the conjugate of the same actual target radial phase. -/
theorem largeInverse_minus (time : Rational) (point : Point site (parameterAt site parameter time)) :
    (largeInverse time point).minus = Basic.conj
      (Twist.phase (time * Twist.radialParameter site (parameterAt site parameter time) point.plus)).value ^ 2 *
        point.minus := inverseAt_minus time _ point

/-- The forward map preserves both original radii exactly. -/
theorem largeTransport_norms (time : Rational) (point : Point site parameter) :
    Norm.Basic.normSq (largeTransport time point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (largeTransport time point).minus = Norm.Basic.normSq point.minus := largeAt_norms time _ point

/-- The inverse map preserves both supplied target radii exactly. -/
theorem largeInverse_norms (time : Rational) (point : Point site (parameterAt site parameter time)) :
    Norm.Basic.normSq (largeInverse time point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (largeInverse time point).minus = Norm.Basic.normSq point.minus := inverseAt_norms time _ point

/-- Source and target-fibre computations give the identical increasing radial selector. -/
theorem largeTransport_radialParameter (time : Rational) (point : Point site parameter) :
    Twist.radialParameter site (parameterAt site parameter time) (largeTransport time point).plus =
      Twist.radialParameter site parameter point.plus := by
  unfold Twist.radialParameter
  rewrite [innerRadiusSq_at, (largeTransport_norms time point).1]
  rfl

/-- The inverse retains the same target selector in the original source-fibre formula. -/
theorem largeInverse_radialParameter (time : Rational) (point : Point site (parameterAt site parameter time)) :
    Twist.radialParameter site parameter (largeInverse time point).plus =
      Twist.radialParameter site (parameterAt site parameter time) point.plus := by
  unfold Twist.radialParameter
  rewrite [innerRadiusSq_at, (largeInverse_norms time point).1]
  rfl

/-- The fixed-LARGE map preserves the actual source annulus. -/
theorem largeTransport_contains (time : Rational) (point : Point site parameter)
    (inside : Contains site parameter point.plus) :
    Contains site (parameterAt site parameter time) (largeTransport time point).plus := by
  unfold Contains at inside ⊢
  rewrite [innerRadiusSq_at, (largeTransport_norms time point).1]
  exact inside

/-- Its inverse preserves the actual supplied target annulus. -/
theorem largeInverse_contains (time : Rational) (point : Point site (parameterAt site parameter time))
    (inside : Contains site (parameterAt site parameter time) point.plus) :
    Contains site parameter (largeInverse time point).plus := by
  unfold Contains at inside ⊢
  rewrite [innerRadiusSq_at] at inside
  rewrite [(largeInverse_norms time point).1]
  exact inside

/-- The executable inverse recovers the whole original Point, with no root or frame identification. -/
theorem largeInverse_largeTransport (time : Rational) (point : Point site parameter) :
    largeInverse time (largeTransport time point) = point := by
  change inverseAt time
    (Twist.radialParameter site (parameterAt site parameter time) (largeTransport time point).plus)
    (largeTransport time point) = point
  rewrite [largeTransport_radialParameter]
  exact inverseAt_largeAt time _ point

/-- The forward map recovers the whole supplied actual target Point from the inverse. -/
theorem largeTransport_largeInverse (time : Rational) (point : Point site (parameterAt site parameter time)) :
    largeTransport time (largeInverse time point) = point := by
  change largeAt time (Twist.radialParameter site parameter (largeInverse time point).plus)
    (largeInverse time point) = point
  rewrite [largeInverse_radialParameter]
  exact largeAt_inverseAt time _ point

/-- Initial fixed-LARGE transport is the whole original Point after the explicit parameter-index cast. -/
theorem largeTransport_zero (point : Point site parameter) :
    (largeTransport 0 point).castParameter (parameter_zero site parameter) = point := largeAt_zero _ point

/-- The endpoint is exactly the existing inverse coordinate twist twice, preserving the original increasing selector.

This compares two independently defined conic maps. It is neither a name
for a positive geometric transvection nor a global complement return.
-/
theorem largeTransport_one (point : Point site parameter) :
    (largeTransport 1 point).castParameter (parameter_one site parameter) =
      annularTwistInverse (annularTwistInverse point) := by
  apply Point.coordinates_eq
  · rewrite [Point.castParameter_plus, largeTransport_plus, Fraction.Field.one_mul, Twist.phase_one_value,
      annularTwistInverse_plus (annularTwistInverse point), annularTwistInverse_radialParameter point,
      annularTwistInverse_plus point]
    ring1
  · rewrite [Point.castParameter_minus, largeTransport_minus, Fraction.Field.one_mul,
      annularTwistInverse_minus (annularTwistInverse point), annularTwistInverse_radialParameter point,
      annularTwistInverse_minus point]
    ring1

/-- On the inner boundary the whole map fixes LARGE minus and scales SMALL plus by the squared loop. -/
theorem largeTransport_inner (time : Rational) (point : Point site parameter)
    (boundary : Norm.Basic.normSq point.plus = innerRadiusSq site parameter) :
    largeTransport time point = outerTrivialization time point := by
  have radial := Twist.radialParameter_inner boundary
  apply Point.coordinates_eq
  · rewrite [largeTransport_plus, radial, Fraction.Field.mul_zero_direct, Twist.phase_zero_value,
      outerTrivialization_plus]
    have conjugate : Basic.conj (1 : Canonical) = 1 := by decide +kernel
    rewrite [conjugate]
    ring1
  · rewrite [largeTransport_minus, radial, Fraction.Field.mul_zero_direct, Twist.phase_zero_value,
      outerTrivialization_minus]
    ring1

/-- On the outer boundary the whole map fixes LARGE plus and scales SMALL minus by the same squared loop. -/
theorem largeTransport_outer (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (boundary : Norm.Basic.normSq point.plus = outerRadiusSq) :
    largeTransport time point = innerTrivialization time point := by
  have radial := Twist.radialParameter_outer (Twist.proper site parameter bound) boundary
  apply Point.coordinates_eq
  · rewrite [largeTransport_plus, radial, Fraction.Field.mul_one_direct, innerTrivialization_plus]
    let loop := Twist.phase time
    change loop.value ^ 2 * Basic.conj loop.value ^ 2 * point.plus = point.plus
    rewrite [square_product]
    ring1
  · rewrite [largeTransport_minus, radial, Fraction.Field.mul_one_direct, innerTrivialization_minus]
    rfl

/-- Clip the SAME increasing original radial selector to extend the transport over both conic ends. -/
@[expose] def endProfile (site : Fin 2) (parameter coordinate : Canonical) : Rational :=
  Interval.Unit.clamp (Twist.radialParameter site parameter coordinate)

/-- The clipped selector is always an actual unit-interval parameter. -/
theorem endProfile_inside (site : Fin 2) (parameter coordinate : Canonical) :
    0 ≤ endProfile site parameter coordinate ∧ endProfile site parameter coordinate ≤ 1 :=
  Interval.Unit.clamp_inside _

/-- On the original admitted annulus, clipping preserves the original increasing selector exactly. -/
theorem endProfile_eq {coordinate : Canonical}
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inside : Contains site parameter coordinate) :
    endProfile site parameter coordinate = Twist.radialParameter site parameter coordinate :=
  Interval.Unit.clamp_eq (Twist.radialParameter_inside bound inside)

/-- The whole inner conic end has zero clipped profile, with proper width derived from the admitted local bound. -/
theorem endProfile_inner {coordinate : Canonical}
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inner : Norm.Basic.normSq coordinate ≤ innerRadiusSq site parameter) :
    endProfile site parameter coordinate = 0 := by
  have width := Fraction.Order.Arithmetic.sub_pos_direct (Twist.proper site parameter bound)
  have low : Twist.radialParameter site parameter coordinate ≤ 0 := by
    unfold Twist.radialParameter
    apply (Fraction.Order.Field.div_le_iff_pos width).mpr
    calc
      _ ≤ innerRadiusSq site parameter - innerRadiusSq site parameter :=
        Fraction.Order.Arithmetic.sub_le_sub_right_direct inner (innerRadiusSq site parameter)
      _ = 0 * (outerRadiusSq - innerRadiusSq site parameter) := by ring1
  unfold endProfile Interval.Unit.clamp
  rewrite [ite_eq_left low]
  rfl

/-- The whole outer conic end has unit clipped profile, with no new radius or tolerance premise. -/
theorem endProfile_outer {coordinate : Canonical}
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (outer : outerRadiusSq ≤ Norm.Basic.normSq coordinate) : endProfile site parameter coordinate = 1 := by
  have width := Fraction.Order.Arithmetic.sub_pos_direct (Twist.proper site parameter bound)
  have high : 1 ≤ Twist.radialParameter site parameter coordinate := by
    unfold Twist.radialParameter
    apply (Fraction.Order.Field.le_div_iff_pos width).mpr
    calc
      _ = outerRadiusSq - innerRadiusSq site parameter := by ring1
      _ ≤ Norm.Basic.normSq coordinate - innerRadiusSq site parameter :=
        Fraction.Order.Arithmetic.sub_le_sub_right_direct outer (innerRadiusSq site parameter)
  have notLow : ¬ Twist.radialParameter site parameter coordinate ≤ 0 := by
    intro low
    exact (by decide +kernel : ¬ (1 : Rational) ≤ 0) (high.trans low)
  unfold endProfile Interval.Unit.clamp
  rewrite [ite_eq_right notLow, ite_eq_left high]
  rfl

/-- Extend fixed-LARGE transport over both conic ends through the SAME original clipped scalar branch logic. -/
def endTransport (time : Rational) (point : Point site parameter) : Point site (parameterAt site parameter time) :=
  largeAt time (endProfile site parameter point.plus) point

/-- Invert that extension using the actual target radius and the identical clipped selector. -/
def endInverse (time : Rational) (point : Point site (parameterAt site parameter time)) : Point site parameter :=
  inverseAt time (endProfile site (parameterAt site parameter time) point.plus) point

/-- Read the actual loop/conjugate factor in the extended first coordinate. -/
theorem endTransport_plus (time : Rational) (point : Point site parameter) :
    (endTransport time point).plus = (Twist.phase time).value ^ 2 *
      Basic.conj (Twist.phase (time * endProfile site parameter point.plus)).value ^ 2 * point.plus :=
  largeAt_plus time _ point

/-- Read the exact clipped radial phase in the extended second coordinate. -/
theorem endTransport_minus (time : Rational) (point : Point site parameter) :
    (endTransport time point).minus =
      (Twist.phase (time * endProfile site parameter point.plus)).value ^ 2 * point.minus := largeAt_minus time _ point

/-- The end extension preserves both original squared radii. -/
theorem endTransport_norms (time : Rational) (point : Point site parameter) :
    Norm.Basic.normSq (endTransport time point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (endTransport time point).minus = Norm.Basic.normSq point.minus := largeAt_norms time _ point

/-- The executable end inverse preserves both actual target squared radii. -/
theorem endInverse_norms (time : Rational) (point : Point site (parameterAt site parameter time)) :
    Norm.Basic.normSq (endInverse time point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (endInverse time point).minus = Norm.Basic.normSq point.minus := inverseAt_norms time _ point

/-- The source and target end-profile computations are exactly the same retained scalar. -/
theorem endTransport_profile (time : Rational) (point : Point site parameter) :
    endProfile site (parameterAt site parameter time) (endTransport time point).plus =
      endProfile site parameter point.plus := by
  unfold endProfile Twist.radialParameter
  rewrite [innerRadiusSq_at, (endTransport_norms time point).1]
  rfl

/-- The inverse computes that identical clipped profile at its own actual source-fibre radius. -/
theorem endInverse_profile (time : Rational) (point : Point site (parameterAt site parameter time)) :
    endProfile site parameter (endInverse time point).plus =
      endProfile site (parameterAt site parameter time) point.plus := by
  unfold endProfile Twist.radialParameter
  rewrite [innerRadiusSq_at, (endInverse_norms time point).1]
  rfl

/-- The end inverse undoes the whole extended forward Point map. -/
theorem endInverse_endTransport (time : Rational) (point : Point site parameter) :
    endInverse time (endTransport time point) = point := by
  change inverseAt time (endProfile site (parameterAt site parameter time) (endTransport time point).plus)
    (endTransport time point) = point
  rewrite [endTransport_profile]
  exact inverseAt_largeAt time _ point

/-- The extended forward map undoes its executable inverse on the whole supplied target Point. -/
theorem endTransport_endInverse (time : Rational) (point : Point site (parameterAt site parameter time)) :
    endTransport time (endInverse time point) = point := by
  change largeAt time (endProfile site parameter (endInverse time point).plus) (endInverse time point) = point
  rewrite [endInverse_profile]
  exact largeAt_inverseAt time _ point

/-- On the actual source annulus the end extension is the SAME fixed-LARGE map, not another path or owner. -/
theorem endTransport_eq_large (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inside : Contains site parameter point.plus) : endTransport time point = largeTransport time point := by
  unfold endTransport largeTransport
  rewrite [endProfile_eq bound inside]
  rfl

/-- Throughout the inner end the entire transport fixes LARGE minus and follows the actual squared-loop plus map. -/
theorem endTransport_inner (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inner : Norm.Basic.normSq point.plus ≤ innerRadiusSq site parameter) :
    endTransport time point = outerTrivialization time point := by
  have radial := endProfile_inner bound inner
  apply Point.coordinates_eq
  · rewrite [endTransport_plus, radial, Fraction.Field.mul_zero_direct, Twist.phase_zero_value,
      outerTrivialization_plus]
    have conjugate : Basic.conj (1 : Canonical) = 1 := by decide +kernel
    rewrite [conjugate]
    ring1
  · rewrite [endTransport_minus, radial, Fraction.Field.mul_zero_direct,
      Twist.phase_zero_value, outerTrivialization_minus]
    ring1

/-- Throughout the outer end the entire transport fixes LARGE plus and follows the actual squared-loop minus map. -/
theorem endTransport_outer (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (outer : outerRadiusSq ≤ Norm.Basic.normSq point.plus) :
    endTransport time point = innerTrivialization time point := by
  have radial := endProfile_outer bound outer
  apply Point.coordinates_eq
  · rewrite [endTransport_plus, radial, Fraction.Field.mul_one_direct, innerTrivialization_plus]
    let loop := Twist.phase time
    change loop.value ^ 2 * Basic.conj loop.value ^ 2 * point.plus = point.plus
    rewrite [square_product]
    ring1
  · rewrite [endTransport_minus, radial, Fraction.Field.mul_one_direct, innerTrivialization_minus]
    rfl

/-- The actual LARGE inner-end coordinate stays fixed for every rational meridian time. -/
theorem endTransport_inner_large (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inner : Norm.Basic.normSq point.plus ≤ innerRadiusSq site parameter) :
    (endTransport time point).minus = point.minus :=
  (congrArg Point.minus (endTransport_inner time point bound inner)).trans (outerTrivialization_minus time point)

/-- The actual LARGE outer-end coordinate stays fixed for every rational meridian time. -/
theorem endTransport_outer_large (time : Rational) (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (outer : outerRadiusSq ≤ Norm.Basic.normSq point.plus) :
    (endTransport time point).plus = point.plus :=
  (congrArg Point.plus (endTransport_outer time point bound outer)).trans (innerTrivialization_plus time point)

/-- On the original annulus, the extended endpoint is exactly the existing inverse coordinate twist squared. -/
theorem endTransport_one (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inside : Contains site parameter point.plus) :
    (endTransport 1 point).castParameter (parameter_one site parameter) =
      annularTwistInverse (annularTwistInverse point) :=
  (congrArg (fun actual : Point site (parameterAt site parameter 1) =>
    actual.castParameter (parameter_one site parameter)) (endTransport_eq_large 1 point bound inside)).trans
      (largeTransport_one point)

/-- The complete inner-end Point returns at time one, without asserting any global complement return. -/
theorem endTransport_one_inner (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (inner : Norm.Basic.normSq point.plus ≤ innerRadiusSq site parameter) :
    (endTransport 1 point).castParameter (parameter_one site parameter) = point := by
  rewrite [endTransport_inner 1 point bound inner]
  apply Point.coordinates_eq
  · rewrite [Point.castParameter_plus, outerTrivialization_plus, Twist.phase_one_value]
    ring1
  · rewrite [Point.castParameter_minus, outerTrivialization_minus]
    rfl

/-- The complete outer-end Point also returns, retaining the same explicit parameter-index equality. -/
theorem endTransport_one_outer (point : Point site parameter)
    (bound : Norm.Basic.normSq (parameter - criticalValue site) ≤ (1 / 64 : Rational))
    (outer : outerRadiusSq ≤ Norm.Basic.normSq point.plus) :
    (endTransport 1 point).castParameter (parameter_one site parameter) = point := by
  rewrite [endTransport_outer 1 point bound outer]
  apply Point.coordinates_eq
  · rewrite [Point.castParameter_plus, innerTrivialization_plus]
    rfl
  · rewrite [Point.castParameter_minus, innerTrivialization_minus, Twist.phase_one_value]
    ring1

/-- Initial end transport is the whole original Point, with the actual fibre-index equality explicit. -/
theorem endTransport_zero (point : Point site parameter) :
    (endTransport 0 point).castParameter (parameter_zero site parameter) = point := largeAt_zero _ point

/-- The fixed-LARGE map retains exactly the original phase-squared smoothing trajectory. -/
theorem largeTransport_product (time : Rational) (point : Point site parameter) :
    (largeTransport time point).plus * (largeTransport time point).minus =
      (Twist.phase time).value ^ 2 * smoothing site parameter :=
  (largeTransport time point).equation.trans (smoothing_at site parameter time)

/-- The end extension has the SAME squared smoothing law throughout both ends and the middle annulus. -/
theorem endTransport_product (time : Rational) (point : Point site parameter) :
    (endTransport time point).plus * (endTransport time point).minus =
      (Twist.phase time).value ^ 2 * smoothing site parameter :=
  (endTransport time point).equation.trans (smoothing_at site parameter time)

/-- The actual relative fibre rotation changes the original local transport into fixed-LARGE transport.

Its multiplier is L squared times conjugate A to the fourth power. The
normalization uses the supplied Point's own current radius, so it applies
to the actual target of the original transport without replacing a fibre.
-/
def relativeCorrection (time : Rational) (point : Point site parameter) : Point site parameter :=
  let loop := Twist.phase time
  let radial := Twist.phase (time * Twist.radialParameter site parameter point.plus)
  let factor := loop.value ^ 2 * Basic.conj radial.value ^ 4
  have unit : Norm.Basic.normSq factor = 1 := by
    change Norm.Basic.normSq (loop.value ^ 2 * Basic.conj radial.value ^ 4) = 1
    rewrite [Norm.Basic.normSq_mul, Norm.Power.normSq_pow, Norm.Power.normSq_pow,
      Norm.Basic.normSq_conj, loop.unit, radial.unit]
    decide +kernel
  point.rotate factor unit

/-- Read the relative rotation's exact multiplier in the original first coordinate. -/
theorem relativeCorrection_plus (time : Rational) (point : Point site parameter) :
    (relativeCorrection time point).plus = point.plus *
      ((Twist.phase time).value ^ 2 *
        Basic.conj (Twist.phase (time * Twist.radialParameter site parameter point.plus)).value ^ 4) := by
  unfold relativeCorrection
  exact Point.rotate_plus _ _ _

/-- Read the independently conjugate multiplier in the original second coordinate. -/
theorem relativeCorrection_minus (time : Rational) (point : Point site parameter) :
    (relativeCorrection time point).minus = Basic.conj (Twist.phase time).value ^ 2 *
      (Twist.phase (time * Twist.radialParameter site parameter point.plus)).value ^ 4 * point.minus := by
  unfold relativeCorrection
  rewrite [Point.rotate_minus, Basic.conj_mul, Power.conj_pow, Power.conj_pow, Basic.conj_conj]
  ring1

/-- The relative correction preserves both current-fibre squared radii. -/
theorem relativeCorrection_norms (time : Rational) (point : Point site parameter) :
    Norm.Basic.normSq (relativeCorrection time point).plus = Norm.Basic.normSq point.plus ∧
      Norm.Basic.normSq (relativeCorrection time point).minus = Norm.Basic.normSq point.minus := by
  unfold relativeCorrection
  exact ⟨Point.rotate_plus_normSq _ _ _, Point.rotate_minus_normSq _ _ _⟩

/-- The actual relative correction sends the original transport to the new fixed-LARGE map on the whole Point. -/
theorem relativeCorrection_transport (time : Rational) (point : Point site parameter) :
    relativeCorrection time (transport time point) = largeTransport time point := by
  let loop := Twist.phase time
  let radial := Twist.phase (time * Twist.radialParameter site parameter point.plus)
  apply Point.coordinates_eq
  · rewrite [relativeCorrection_plus, radialParameter_transport, transport_plus, largeTransport_plus]
    change (radial.value ^ 2 * point.plus) *
      (loop.value ^ 2 * Basic.conj radial.value ^ 4) =
      loop.value ^ 2 * Basic.conj radial.value ^ 2 * point.plus
    calc
      _ = (loop.value ^ 2 * Basic.conj radial.value ^ 2 * point.plus) *
          (radial.value ^ 2 * Basic.conj radial.value ^ 2) := by ring1
      _ = _ := by rewrite [square_product]; ring1
  · rewrite [relativeCorrection_minus, radialParameter_transport, transport_minus, largeTransport_minus]
    change Basic.conj loop.value ^ 2 * radial.value ^ 4 *
      (loop.value ^ 2 * Basic.conj radial.value ^ 2 * point.minus) = radial.value ^ 2 * point.minus
    calc
      _ = (loop.value ^ 2 * Basic.conj loop.value ^ 2) *
          (radial.value ^ 2 * Basic.conj radial.value ^ 2) * (radial.value ^ 2 * point.minus) := by ring1
      _ = _ := by rewrite [square_product loop, square_product radial]; ring1

/-- Exact fibre-index transport preserves the whole relative correction, without any frame or root identity. -/
theorem relativeCorrection_castParameter {first last : Canonical} (same : first = last)
    (time : Rational) (point : Point site first) :
    (relativeCorrection time point).castParameter same = relativeCorrection time (point.castParameter same) := by
  cases same
  apply Point.coordinates_eq
  · rewrite [Point.castParameter_plus, relativeCorrection_plus, relativeCorrection_plus, Point.castParameter_plus]
    rfl
  · rewrite [Point.castParameter_minus, relativeCorrection_minus, relativeCorrection_minus,
      Point.castParameter_plus, Point.castParameter_minus]
    rfl

/-- The relative correction ends at the FOURTH inverse coordinate twist, not the identity of the annulus.

Both boundary Points return, but this complete map retains a nontrivial
interior twist. The equality follows from literal phase factors and four
applications of the original inverse map; no phase-addition or reversal
identity is assumed.
-/
theorem relativeCorrection_one (point : Point site parameter) :
    relativeCorrection 1 point =
      annularTwistInverse (annularTwistInverse (annularTwistInverse (annularTwistInverse point))) := by
  have first := annularTwistInverse_radialParameter point
  have second := (annularTwistInverse_radialParameter (annularTwistInverse point)).trans first
  have third := (annularTwistInverse_radialParameter
    (annularTwistInverse (annularTwistInverse point))).trans second
  apply Point.coordinates_eq
  · rewrite [relativeCorrection_plus, Fraction.Field.one_mul, Twist.phase_one_value,
      annularTwistInverse_plus (annularTwistInverse (annularTwistInverse (annularTwistInverse point))), third,
      annularTwistInverse_plus (annularTwistInverse (annularTwistInverse point)), second,
      annularTwistInverse_plus (annularTwistInverse point), first, annularTwistInverse_plus point]
    ring1
  · rewrite [relativeCorrection_minus, Fraction.Field.one_mul, Twist.phase_one_value,
      annularTwistInverse_minus (annularTwistInverse (annularTwistInverse (annularTwistInverse point))), third,
      annularTwistInverse_minus (annularTwistInverse (annularTwistInverse point)), second,
      annularTwistInverse_minus (annularTwistInverse point), first, annularTwistInverse_minus point]
    have conjugate : Basic.conj (1 : Canonical) = 1 := by decide +kernel
    rewrite [conjugate]
    ring1

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Twist.Meridian

end
