module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original circle expression and differential reduction

The original ascending rational expression is retained as a numerator and
denominator pair. Its actual Gaussian evaluation and domain agree with the
original nonzero-base circle's checked turning differential at every original
rational parameter. The prepared original derivative and path caches are
adopted without reconstruction.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve

/-- The original stereographic kernel retains numerator two and denominator one plus parameter squared. -/
@[expose] def kernel : RationalPolynomial := ⟨⟨[2]⟩, ⟨[1, 0, 1]⟩⟩

/-- The original kernel numerator evaluates to the same embedded constant two at every original parameter. -/
theorem kernel_numerator (parameter : Rational) :
    GaussianEvaluation.eval kernel.numerator (Gaussian.Cast.Path.ofCoordinate parameter) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate 2 := by
  change GaussianEvaluation.eval kernel.numerator (Gaussian.RationalEmbedding.ComplexLog.scalar parameter) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 2 + parameter * 0 = (2 : Rational)
    ring1
  · rfl

/-- The original kernel denominator evaluates to the same embedded one plus the original parameter squared. -/
theorem kernel_denominator (parameter : Rational) :
    GaussianEvaluation.eval kernel.denominator (Gaussian.Cast.Path.ofCoordinate parameter) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (1 + parameter ^ 2) := by
  change GaussianEvaluation.eval kernel.denominator (Gaussian.RationalEmbedding.ComplexLog.scalar parameter) = _
  rewrite [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change 1 + parameter * (0 + parameter * (1 + parameter * 0)) = 1 + parameter ^ 2
    ring1
  · rfl

/-- The original kernel's actual rational denominator is nonzero at every original rational parameter. -/
theorem kernel_scalar_denominator_nonzero (parameter : Rational) : 1 + parameter ^ 2 ≠ 0 := by
  intro zero
  apply denominator_real_nonzero parameter
  exact (Rat.Fraction.add_comm _ _).trans zero

/-- The original kernel retains its actual nonzero Gaussian denominator domain at every original parameter. -/
theorem kernel_defined (parameter : Rational) : kernel.Defined (Gaussian.Cast.Path.ofCoordinate parameter) := by
  dsimp only [RationalPolynomial.Defined]
  rewrite [kernel_denominator]
  intro zero
  exact kernel_scalar_denominator_nonzero parameter (congrArg Gaussian.Basic.re zero)

/-- The same original rational expression evaluates to its exact actual stereographic turning kernel. -/
theorem kernel_eval (parameter : Rational) :
    kernel.eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (2 / (1 + parameter ^ 2)) := by
  dsimp only [RationalPolynomial.eval]
  rewrite [kernel_numerator, kernel_denominator]
  exact (Gaussian.RationalEmbedding.coordinate_div 2 _ (kernel_scalar_denominator_nonzero parameter)).symm

/-- An original nonzero Gaussian base gives a nonzero original circle point at every rational parameter. -/
theorem point_nonzero (base : Canonical) (baseNonzero : base ≠ 0) (parameter : Rational) :
    (circle base).point parameter ≠ 0 := by
  rewrite [circle_point_scale]
  exact Gaussian.Field.mul_ne_zero_direct baseNonzero (unit_point_nonzero parameter)

/-- Adopt the prepared original circle caches and prove the same original kernel's whole-interval differential pullback.

Every original parameter has both nonzero original denominators and a nonzero
original point. The checked identity is the actual quotient-rule turning form,
including the opposite original base; no winding or proposed integer is input.
-/
theorem pullback {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    (prepared : Turning.Prepared (circle base) start stop) (interval : Interval.Bounds) :
    Turning.Pullback prepared kernel 1 interval := by
  refine ⟨by decide, fun time _inside => circle_denominator_ne base time,
    ?_, fun time _inside => kernel_defined time, ?_⟩
  · intro time _inside
    let point : Canonical := (circle base).point time
    change (⟨point.re, point.im⟩ : Pair Rational 1) ≠ 0
    exact pair_nonzero point (point_nonzero base baseNonzero time)
  · intro time _inside
    rewrite [kernel_eval]
    exact congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (turning_pullback base baseNonzero prepared.differential time).symm

/-- The same retained denominator-cleared circle path has its exact original sum-of-squares reading.

The original quotient-path cache is the original circle point scaled by
its actual denominator quadrance. Circle quadrance preservation therefore
identifies the genuine polynomial norm at every original parameter.
-/
theorem path_normSq {start stop : Rational} (base : Canonical)
    (prepared : Turning.Prepared (circle base) start stop) (time : Rational) :
    prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
      (1 + time ^ 2) ^ 4 * Canonical.normSq base := by
  have reading := congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2)
    (prepared.value_eq 1 time (circle_denominator_ne base time))
  change prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
    (((circle base).denominatorAt time).normSq * ((circle base).point time).re) ^ 2 +
      (((circle base).denominatorAt time).normSq * ((circle base).point time).im) ^ 2 at reading
  calc
    _ = ((circle base).denominatorAt time).normSq ^ 2 * Canonical.normSq ((circle base).point time) :=
      reading.trans (by dsimp only [Canonical.normSq]; ring1)
    _ = (1 + time ^ 2) ^ 4 * Canonical.normSq base := by
      rw [normSq_circle_point, circle_denominatorAt]
      dsimp only [Canonical.normSq]
      ring1

/-- Certify whole-interval clearance of the same original circle polynomial cache from its actual nonzero base.

The retained bound is the original base quadrance. The exact polynomial
norm formula proves it uniformly, including original axis endpoints;
no sampled signs or scanner outcome supplies nonvanishing evidence.
-/
@[expose] def clearance {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    (prepared : Turning.Prepared (circle base) start stop) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart interval where
  bound := Canonical.normSq base
  positive := by
    have positive := Gaussian.Norm.Basic.normSq_pos baseNonzero
    rw [Gaussian.Norm.Basic.normSq_eq_canonical] at positive
    exact positive
  lower := by
    intro time _inside
    rw [path_normSq]
    have oneBound : (1 : Rational) ≤ 1 + time ^ 2 := by
      calc
        (1 : Rational) = 0 + 1 := by ring1
        _ ≤ time ^ 2 + 1 := Arithmetic.add_le_add_right_direct
          (Arithmetic.sq_nonneg_direct time) 1
        _ = 1 + time ^ 2 := by ring1
    have powerBound := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) oneBound 4
    change (1 : Rational) ≤ (1 + time ^ 2) ^ 4 at powerBound
    calc
      Canonical.normSq base = 1 * Canonical.normSq base := (Rat.Fraction.Field.one_mul _).symm
      _ ≤ (1 + time ^ 2) ^ 4 * Canonical.normSq base :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct powerBound (Canonical.normSq_nonneg base)

/-- Construct the original circle's finite comparison from its actual retained whole-path clearance.

The existing early-success scanner retains original signed-chain and
strict whole-cell certificates. It materializes the geometric traversal
once from that same resolution; no candidate winding is accepted.
-/
@[expose] def comparison {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    (prepared : Turning.Prepared (circle base) start stop) (proper : start < stop) :
    Turn.Path.Winding.Comparison prepared.edge (1 : Rational) := by
  have edgeProper : prepared.edge.start < prepared.edge.stop := by
    rw [prepared.edge_eq]
    exact proper
  let certificate := clearance base baseNonzero prepared ⟨prepared.edge.start, prepared.edge.stop, edgeProper.le⟩
  exact Turn.Path.Winding.Comparison.scan prepared.edge (by decide)
    edgeProper certificate

/-- Construct the original descending circle comparison from its genuine whole-path clearance.

The same supplied differential and denominator-cleared polynomial path
remain in the original preparation. One forward scan of its reversed
owner retains every whole-cell certificate and endpoint normalization;
the existing reversal reads its signed crossings, raw winding and lift.
No endpoint-only, proposed winding or small-angle premise is used.
-/
def reverseComparison {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    (prepared : Turning.Prepared (circle base) start stop) (proper : stop < start) :
    Turn.Path.Winding.Reversal prepared.edge (1 : Rational) := by
  have edgeProper : prepared.edge.stop < prepared.edge.start := by
    rewrite [prepared.edge_eq]
    exact proper
  let certificate := clearance base baseNonzero prepared ⟨prepared.edge.stop, prepared.edge.start, edgeProper.le⟩
  exact ⟨Turn.Path.Winding.Comparison.scan prepared.edge.reverse (by decide) edgeProper certificate⟩

/-- A nonnegative original circle parameter has nonnegative imaginary coordinate. -/
theorem point_imaginary_nonnegative (parameter : Rational) (nonnegative : 0 ≤ parameter) :
    0 ≤ ((circle 1).point parameter).im := by
  have denominatorPositive : 0 < parameter ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct parameter) (by decide)
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := parameter ^ 2 + 1) _ denominatorPositive
  rewrite [Rat.Fraction.Field.zero_mul_direct, (point_coordinates parameter).2]
  exact Arithmetic.mul_nonneg_direct (by decide) nonnegative

/-- A negative original circle parameter has strictly negative imaginary coordinate. -/
private theorem point_imaginary_negative (parameter : Rational) (negative : parameter < 0) :
    ((circle 1).point parameter).im < 0 := by
  have denominatorPositive : 0 < parameter ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct parameter) (by decide)
  apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := parameter ^ 2 + 1) _ denominatorPositive
  rewrite [Rat.Fraction.Field.zero_mul_direct, (point_coordinates parameter).2]
  exact Arithmetic.mul_neg_of_pos_of_neg_direct (by decide) negative

/-- A supplied original circle-parameter path derives its independent geometric signed cut count.

The actual prepared curve and its independently retained comparison share
their original proper physical interval. True domain and point readbacks
identify the parameter as a signed multiple of elapsed time. Coordinate
signs telescope the comparison's original whole-cell cover, including the
initial positive axis and stationary case; neither a raw winding reading
nor a source, endpoint potential or proposed correction is an input.
-/
theorem parameter_crossings {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = if coefficient < 0 then -1 else 0 := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
    rewrite [initialTime, terminalTime] at contained
    exact contained
  have imaginary (time : Rational) (lower : start ≤ time) (upper : time ≤ stop) :
      prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq *
        ((circle 1).point (coefficient * (time - start))).im := by
    have actual := congrArg Pair.im (prepared.value_eq 1 time (defined time lower upper))
    change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at actual
    rewrite [points time lower upper] at actual
    exact actual
  by_cases negative : coefficient < 0
  · rewrite [ite_eq_left negative]
    have afterNegative (time : Rational) (after : start < time) (upper : time ≤ stop) :
        prepared.edge.imagPart.eval time < 0 := by
      rewrite [imaginary time after.le upper]
      exact Arithmetic.mul_neg_of_pos_of_neg_direct (prepared.scale_positive time (defined time after.le upper))
        (point_imaginary_negative _ (Arithmetic.mul_neg_of_neg_of_pos_direct negative
          (Arithmetic.sub_pos_direct after)))
    have pointInitial : curve.point start = 1 := by
      rewrite [points start (Basic.le_refl _) proper.le, show coefficient * (start - start) = 0 by ring1,
        circle_point_zero]
      rfl
    have initialReal : 0 < prepared.edge.realPart.eval start := by
      have actual := congrArg Pair.re (prepared.value_eq 1 start (defined start (Basic.le_refl _) proper.le))
      change prepared.edge.realPart.eval start = (curve.denominatorAt start).normSq * (curve.point start).re at actual
      rewrite [pointInitial] at actual
      change prepared.edge.realPart.eval start = (curve.denominatorAt start).normSq * 1 at actual
      rewrite [Rat.Fraction.Field.mul_one_direct] at actual
      exact actual.symm ▸ prepared.scale_positive start (defined start (Basic.le_refl _) proper.le)
    have initialImaginary : prepared.edge.imagPart.eval start = 0 := by
      have actual := congrArg Pair.im (prepared.value_eq 1 start (defined start (Basic.le_refl _) proper.le))
      change prepared.edge.imagPart.eval start = (curve.denominatorAt start).normSq * (curve.point start).im at actual
      rewrite [pointInitial] at actual
      change prepared.edge.imagPart.eval start = (curve.denominatorAt start).normSq * 0 at actual
      exact actual.trans (Rat.Fraction.Field.mul_zero_direct _)
    have signs (time : Rational) (contained : comparison.interval.Contains time) :
        Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Turn.Path.cutSign true start time := by
      have bounds := inside time contained
      by_cases initial : time = start
      · rewrite [initial, initialImaginary, Turn.Path.cutSign_at_cut]
        rfl
      · have after := lt_of_le_of_ne bounds.1 (Ne.symm initial)
        have opposite : -(time - start) < 0 :=
          (show -(time - start) = (-1 : Rational) * (time - start) by ring1).trans_lt
            (Arithmetic.mul_neg_of_neg_of_pos_direct (by decide) (Arithmetic.sub_pos_direct after))
        change Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Sign.ofCoordinate (-(time - start))
        exact (Sign.ofCoordinate_of_neg (afterNegative time after bounds.2)).trans
          (Sign.ofCoordinate_of_neg opposite).symm
    have reading := comparison.traversal.cover.crossings_of_positiveCut true start signs initialReal
    rewrite [initialTime, terminalTime, initialImaginary,
      Sign.ofCoordinate_of_neg (afterNegative stop proper (Basic.le_refl _))] at reading
    exact comparison.traversal.crossings_eq.trans reading
  · rewrite [ite_eq_right negative]
    have nonnegative : 0 ≤ coefficient := Arithmetic.le_of_not_gt_direct negative
    apply comparison.traversal.crossings_eq.trans
    apply comparison.traversal.cover.crossings_of_imaginary_nonnegative
    intro time contained
    have bounds := inside time contained
    rewrite [imaginary time bounds.1 bounds.2]
    exact Arithmetic.mul_nonneg_direct (prepared.scale_positive time (defined time bounds.1 bounds.2)).le
      (point_imaginary_nonnegative _ (Arithmetic.mul_nonneg_direct nonnegative
        (Arithmetic.sub_nonneg_direct bounds.1)))

/-- A signed elapsed-time circle path starts on the included ray of its original retained endpoint sample.

The physical point law gives the unit initial point. The original cleared
edge's positive denominator quadrance identifies that same cached sample
direction, without constructing a normalization or replacing its path.
-/
theorem parameter_initial_direction {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.initial.direction = Turn.Direction.one := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have domain : curve.denominatorAt comparison.interval.lower ≠ 0 := by
    rewrite [initialTime]
    exact defined start (Basic.le_refl _) proper.le
  have point : curve.point comparison.interval.lower = 1 := by
    rewrite [initialTime, points start (Basic.le_refl _) proper.le,
      show coefficient * (start - start) = 0 by ring1, circle_point_zero]
    rfl
  apply comparison.traversal.initial.direction_eq_of_scale
    (curve.denominatorAt comparison.interval.lower).normSq (prepared.scale_positive _ domain) Turn.Direction.one
  have actual := prepared.value_eq 1 comparison.interval.lower domain
  change Turn.Path.value prepared.edge 1 comparison.interval.lower =
    Pair.scale (curve.denominatorAt comparison.interval.lower).normSq
      ⟨(curve.point comparison.interval.lower).re, (curve.point comparison.interval.lower).im⟩ at actual
  rewrite [point] at actual
  exact actual

/-- The original signed circle scan has its complete terminal lift and geometrically determined integer correction.

The same actual terminal direction remains cached. Its full signed turn
combines that ray with the original whole-path cover's derived negative,
positive or stationary cut correction; no winding equality is an input.
-/
theorem parameter_turn {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.turn =
      Turn.Lifted.compose (Turn.Lifted.positiveTurn comparison.traversal.positive
        comparison.traversal.terminal.direction)
        (Turn.Lifted.integerTurns comparison.traversal.positive (if coefficient < 0 then -1 else 0)) := by
  have initial := parameter_initial_direction prepared proper coefficient defined points comparison
  have crossings := parameter_crossings prepared proper coefficient defined points comparison
  dsimp only [Turn.Path.Traversal.turn]
  rewrite [initial]
  change Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Lifted.zero comparison.traversal.positive).inverse
      (Turn.Lifted.positiveTurn comparison.traversal.positive comparison.traversal.terminal.direction))
    (Turn.Lifted.integerTurns comparison.traversal.positive comparison.traversal.crossings) = _
  rewrite [Turn.Lifted.inverse_zero, Turn.Lifted.zero_compose, crossings]
  rfl

/-- The signed winding of the complete original circle turn is its geometrically computed cut correction.

The included initial ray removes the initial phase. Composition with the
same terminal ray has zero extra carry at the included unit direction,
including the stationary case and every signed elapsed-time coefficient.
-/
theorem parameter_winding {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.turn.winding = if coefficient < 0 then -1 else 0 := by
  rewrite [parameter_turn prepared proper coefficient defined points comparison, Turn.Lifted.compose_winding]
  change 0 + (if coefficient < 0 then (-1 : Int) else 0) +
    Turn.Direction.carry comparison.traversal.positive comparison.traversal.terminal.direction Turn.Direction.one = _
  rewrite [Turn.Direction.carry_one_right, Int.zero_add, Int.add_zero]
  rfl

/-- The two original circle points retain their exact cleared oriented determinant. -/
private theorem point_cross_cleared (first last : Rational) :
    (((circle 1).point first).re * ((circle 1).point last).im -
      ((circle 1).point first).im * ((circle 1).point last).re) *
      (first ^ 2 + 1) * (last ^ 2 + 1) = 2 * (last - first) * (1 + first * last) := by
  have rearrange (a b c d s t : Rational) :
      (a * d - b * c) * s * t = (a * s) * (d * t) - (b * s) * (c * t) := by ring1
  rewrite [rearrange, (point_coordinates first).1, (point_coordinates first).2,
    (point_coordinates last).1, (point_coordinates last).2]
  ring1

/-- Strictly increasing same-sign circle parameters retain positive orientation after one genuine constant base. -/
private theorem based_point_cross_positive (base : Canonical) (nonzero : base ≠ 0)
    (first last : Rational) (ordered : first < last) (sameSign : 0 ≤ first * last) :
    0 < (base * (circle 1).point first).re * (base * (circle 1).point last).im -
      (base * (circle 1).point first).im * (base * (circle 1).point last).re := by
  have cleared := point_cross_cleared first last
  have rhs := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) (Arithmetic.sub_pos_direct ordered))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) sameSign)
  have denominator (time : Rational) : 0 < time ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.sq_nonneg_direct time) (by decide)
  have switched : (last ^ 2 + 1) * ((first ^ 2 + 1) *
      (((circle 1).point first).re * ((circle 1).point last).im -
        ((circle 1).point first).im * ((circle 1).point last).re)) =
      2 * (last - first) * (1 + first * last) :=
    (show (last ^ 2 + 1) * ((first ^ 2 + 1) *
        (((circle 1).point first).re * ((circle 1).point last).im -
          ((circle 1).point first).im * ((circle 1).point last).re)) =
      (((circle 1).point first).re * ((circle 1).point last).im -
        ((circle 1).point first).im * ((circle 1).point last).re) *
        (first ^ 2 + 1) * (last ^ 2 + 1) by ring1).trans cleared
  have oriented : 0 < ((circle 1).point first).re * ((circle 1).point last).im -
      ((circle 1).point first).im * ((circle 1).point last).re :=
    Arithmetic.pos_of_mul_pos_right_direct
      (Arithmetic.pos_of_mul_pos_right_direct (rhs.trans_eq switched.symm) (denominator last).le)
      (denominator first).le
  have norm := Gaussian.Norm.Basic.normSq_pos nonzero
  rewrite [Gaussian.Norm.Basic.normSq_eq_canonical] at norm
  have identity (r i a b c d : Rational) :
      (r * a - i * b) * (r * d + i * c) - (r * b + i * a) * (r * c - i * d) =
      (r * r + i * i) * (a * d - b * c) := by ring1
  change 0 < (base.re * ((circle 1).point first).re - base.im * ((circle 1).point first).im) *
      (base.re * ((circle 1).point last).im + base.im * ((circle 1).point last).re) -
    (base.re * ((circle 1).point first).im + base.im * ((circle 1).point first).re) *
      (base.re * ((circle 1).point last).re - base.im * ((circle 1).point last).im)
  rewrite [identity]
  exact Arithmetic.mul_pos_direct norm oriented

/-- The same original sample lengths transport a based circle determinant to its retained cleared-edge rays. -/
private theorem based_sample_cross_positive {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (base : Canonical) (baseNonzero : base ≠ 0)
    (coordinate : Rational → Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop → curve.point time = base * (circle 1).point (coordinate time))
    {firstTime lastTime : Rational} (first : Turn.Path.Sample prepared.edge 1 firstTime)
    (last : Turn.Path.Sample prepared.edge 1 lastTime)
    (firstLower : start ≤ firstTime) (firstUpper : firstTime ≤ stop)
    (lastLower : start ≤ lastTime) (lastUpper : lastTime ≤ stop)
    (ordered : coordinate firstTime < coordinate lastTime)
    (sameSign : 0 ≤ coordinate firstTime * coordinate lastTime) :
    0 < Turn.Direction.cross first.direction last.direction := by
  have firstValue := prepared.value_eq 1 firstTime (defined firstTime firstLower firstUpper)
  have lastValue := prepared.value_eq 1 lastTime (defined lastTime lastLower lastUpper)
  have determinant :
      (Turn.Path.value prepared.edge 1 firstTime).re * (Turn.Path.value prepared.edge 1 lastTime).im -
        (Turn.Path.value prepared.edge 1 firstTime).im * (Turn.Path.value prepared.edge 1 lastTime).re =
      ((curve.denominatorAt firstTime).normSq * (curve.denominatorAt lastTime).normSq) *
        ((base * (circle 1).point (coordinate firstTime)).re *
          (base * (circle 1).point (coordinate lastTime)).im -
          (base * (circle 1).point (coordinate firstTime)).im *
            (base * (circle 1).point (coordinate lastTime)).re) := by
    rewrite [firstValue, lastValue]
    change ((curve.denominatorAt firstTime).normSq * (curve.point firstTime).re) *
        ((curve.denominatorAt lastTime).normSq * (curve.point lastTime).im) -
      ((curve.denominatorAt firstTime).normSq * (curve.point firstTime).im) *
        ((curve.denominatorAt lastTime).normSq * (curve.point lastTime).re) = _
    rewrite [points firstTime firstLower firstUpper, points lastTime lastLower lastUpper]
    ring1
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (prepared.scale_positive firstTime (defined firstTime firstLower firstUpper))
      (prepared.scale_positive lastTime (defined lastTime lastLower lastUpper)))
    (based_point_cross_positive base baseNonzero _ _ ordered sameSign)
  exact Arithmetic.pos_of_mul_pos_right_direct
    ((positive.trans_eq determinant.symm).trans_eq (first.cross_source_eq last))
    (Arithmetic.mul_pos_direct first.positive last.positive).le
/-- Elapsed parameters on one signed circle path have nonnegative product for every coefficient sign. -/
private theorem elapsed_product_nonnegative (coefficient start first last : Rational)
    (firstLower : start ≤ first) (lastLower : start ≤ last) :
    0 ≤ (coefficient * (first - start)) * (coefficient * (last - start)) := by
  have positive := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct coefficient)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct firstLower) (Arithmetic.sub_nonneg_direct lastLower))
  have identity : coefficient ^ 2 * ((first - start) * (last - start)) =
      (coefficient * (first - start)) * (coefficient * (last - start)) := by ring1
  exact positive.trans_eq identity

/-- A negative original circle coefficient strictly reverses its genuine elapsed parameters. -/
private theorem elapsed_decreasing (coefficient start first last : Rational)
    (negative : coefficient < 0) (ordered : first < last) :
    coefficient * (last - start) < coefficient * (first - start) := by
  have coefficientPositive := Arithmetic.neg_lt_neg_direct negative
  change 0 < -coefficient at coefficientPositive
  have positive := Arithmetic.mul_pos_direct coefficientPositive (Arithmetic.sub_pos_direct ordered)
  have identity : (-coefficient) * (last - first) =
      coefficient * (first - start) - coefficient * (last - start) := by ring1
  exact Arithmetic.lt_of_sub_pos_direct (positive.trans_eq identity)

/-- A genuinely based positive circle parameter gives a sector of the same original compared path.

The original denominator quadrances and both retained sample lengths
transport strict circle determinants. Every actual parameter pair lies
in this sector; no count, winding or proposed turn is supplied.
-/
private theorem based_parameter_sector {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (base : Canonical) (nonzero : base ≠ 0)
    (coefficient : Rational) (positive : 0 < coefficient)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    Turn.Path.SectorSteps prepared.edge comparison.interval comparison.traversal.initial.direction := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
    rewrite [initialTime, terminalTime] at contained
    exact contained
  have increasing (first last : Rational) (ordered : first < last) :
      coefficient * (first - start) < coefficient * (last - start) :=
    Arithmetic.mul_lt_mul_of_pos_left_direct positive (Arithmetic.sub_lt_sub_right_direct ordered start)
  intro firstTime lastTime first last firstInside lastInside ordered
  have firstBounds := inside firstTime firstInside
  have lastBounds := inside lastTime lastInside
  have step := based_sample_cross_positive prepared base nonzero (fun time => coefficient * (time - start))
    defined points first last firstBounds.1 firstBounds.2 lastBounds.1 lastBounds.2
    (increasing firstTime lastTime ordered)
    (elapsed_product_nonnegative coefficient start _ _ firstBounds.1 lastBounds.1)
  refine ⟨step, ?_⟩
  by_cases initial : firstTime = comparison.interval.lower
  · exact .inl (Turn.Path.Sample.direction_eq_of_source_eq first comparison.traversal.initial
      (congrArg (Turn.Path.value prepared.edge 1) initial))
  · have after := lt_of_le_of_ne firstInside.1 (Ne.symm initial)
    have baseInside : comparison.interval.Contains comparison.interval.lower :=
      ⟨Basic.le_refl _, comparison.interval.valid⟩
    have baseBounds := inside comparison.interval.lower baseInside
    exact .inr (.inl ⟨based_sample_cross_positive prepared base nonzero
      (fun time => coefficient * (time - start)) defined points comparison.traversal.initial first
      baseBounds.1 baseBounds.2 firstBounds.1 firstBounds.2
      (increasing _ _ after) (elapsed_product_nonnegative coefficient start _ _ baseBounds.1 firstBounds.1), step⟩)

/-- A genuinely based negative circle parameter gives a reverse sector of the same original compared path.

Every retained sample pair is oppositely ordered by the actual coefficient.
The terminal sample is the sector base, so the included-cut contribution
is derived from the original whole cover rather than a selected endpoint.
-/
private theorem based_parameter_reverse_sector {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (base : Canonical) (nonzero : base ≠ 0)
    (coefficient : Rational) (negative : coefficient < 0)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    Turn.Path.ReverseSectorSteps prepared.edge comparison.interval comparison.traversal.terminal.direction := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
    rewrite [initialTime, terminalTime] at contained
    exact contained
  intro firstTime lastTime first last firstInside lastInside ordered
  have firstBounds := inside firstTime firstInside
  have lastBounds := inside lastTime lastInside
  have step := based_sample_cross_positive prepared base nonzero (fun time => coefficient * (time - start))
    defined points last first lastBounds.1 lastBounds.2 firstBounds.1 firstBounds.2
    (elapsed_decreasing coefficient start _ _ negative ordered)
    (elapsed_product_nonnegative coefficient start _ _ lastBounds.1 firstBounds.1)
  refine ⟨step, ?_⟩
  by_cases terminal : lastTime = comparison.interval.upper
  · exact .inl (Turn.Path.Sample.direction_eq_of_source_eq last comparison.traversal.terminal
      (congrArg (Turn.Path.value prepared.edge 1) terminal))
  · have before := lt_of_le_of_ne lastInside.2 terminal
    have baseInside : comparison.interval.Contains comparison.interval.upper :=
      ⟨comparison.interval.valid, Basic.le_refl _⟩
    have baseBounds := inside comparison.interval.upper baseInside
    exact .inr (.inl ⟨based_sample_cross_positive prepared base nonzero
      (fun time => coefficient * (time - start)) defined points comparison.traversal.terminal last
      baseBounds.1 baseBounds.2 lastBounds.1 lastBounds.2
      (elapsed_decreasing coefficient start _ _ negative before)
      (elapsed_product_nonnegative coefficient start _ _ baseBounds.1 lastBounds.1), step⟩)
/-- The original forward cover contributes exactly the carry between its retained based-circle endpoint samples. -/
private theorem based_parameter_crossings_positive {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Canonical) (nonzero : base ≠ 0) (coefficient : Rational) (positive : 0 < coefficient)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have intervalProper : comparison.interval.lower < comparison.interval.upper := by
    rewrite [initialTime, terminalTime]
    exact proper
  have count := comparison.traversal.cover.crossings_sector comparison.traversal.initial
    comparison.traversal.terminal comparison.traversal.initial.direction intervalProper
    (based_parameter_sector prepared base nonzero coefficient positive defined points comparison)
  rewrite [Turn.Direction.branchCarry_of_not_before _ _
    (Turn.Direction.before_irrefl comparison.traversal.initial.direction)] at count
  exact comparison.traversal.crossings_eq.trans (count.trans (by omega0))

/-- The original reverse cover contributes the true based endpoint carry minus the included positive-cut unit. -/
private theorem based_parameter_crossings_negative {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Canonical) (nonzero : base ≠ 0) (coefficient : Rational) (negative : coefficient < 0)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction - 1 := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have intervalProper : comparison.interval.lower < comparison.interval.upper := by
    rewrite [initialTime, terminalTime]
    exact proper
  have sector : Turn.Path.ReverseSectorSteps prepared.edge comparison.interval
      comparison.traversal.terminal.direction :=
    based_parameter_reverse_sector prepared base nonzero coefficient negative defined points comparison
  have different := (sector comparison.traversal.initial comparison.traversal.terminal
    ⟨Basic.le_refl _, intervalProper.le⟩ ⟨intervalProper.le, Basic.le_refl _⟩ intervalProper).1
  have count := comparison.traversal.cover.crossings_reverse_sector comparison.traversal.initial
    comparison.traversal.terminal comparison.traversal.terminal.direction intervalProper sector
  rewrite [Turn.Direction.branchCarry_of_not_before _ _
    (Turn.Direction.before_irrefl comparison.traversal.terminal.direction)] at count
  have actual := comparison.traversal.crossings_eq.trans count
  rcases Turn.Direction.before_trichotomy comparison.traversal.initial.direction
      comparison.traversal.terminal.direction with forward | same | reverse
  · rewrite [Turn.Direction.branchCarry_of_before _ _ forward] at actual
    rewrite [Turn.Direction.branchCarry_of_not_before _ _ (Turn.Direction.before_asymm _ _ forward)]
    omega0
  · rewrite [same, Turn.Direction.cross_self] at different
    exact False.elim (different.ne rfl)
  · rewrite [Turn.Direction.branchCarry_of_not_before _ _ (Turn.Direction.before_asymm _ _ reverse)] at actual
    rewrite [Turn.Direction.branchCarry_of_before _ _ reverse]
    omega0
/-- A true constant-base circle path derives its original crossing count from the endpoint carry and signed cut.

The same supplied preparation and independently computed comparison are
retained. All-time point and denominator equations give forward or reverse
sector evidence for nonzero coefficients. The stationary branch uses the
original whole-path positive-ray law. The initial ray remains explicit.
-/
public theorem parameter_crossings_mul {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Canonical) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction +
      (if coefficient < 0 then (-1 : Int) else 0) := by
  rcases lt_trichotomy coefficient 0 with negative | zero | positive
  · have original := based_parameter_crossings_negative prepared proper base nonzero coefficient negative
      defined points comparison
    rewrite [ite_eq_left negative]
    omega0
  · have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
    have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
    have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
      change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
      rewrite [initialTime, terminalTime] at contained
      exact contained
    have constant (time : Rational) (lower : start ≤ time) (upper : time ≤ stop) : curve.point time = base := by
      have actual := points time lower upper
      rewrite [zero, Rat.Fraction.zero_mul, circle_point_zero, Gaussian.Basic.mul_one] at actual
      exact actual
    have scalePositive (time : Rational) (contained : comparison.interval.Contains time) :
        0 < (curve.denominatorAt time).normSq :=
      prepared.scale_positive time (defined time (inside time contained).1 (inside time contained).2)
    have values (time : Rational) (contained : comparison.interval.Contains time) :
        Turn.Path.value prepared.edge 1 time = Pair.scale (curve.denominatorAt time).normSq
          (⟨base.re, base.im⟩ : Pair Rational 1) := by
      have bounds := inside time contained
      have actual := prepared.value_eq 1 time (defined time bounds.1 bounds.2)
      change Turn.Path.value prepared.edge 1 time = Pair.scale (curve.denominatorAt time).normSq
        (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational 1) at actual
      rewrite [constant time bounds.1 bounds.2] at actual
      exact actual
    have count := comparison.crossings_of_positive_ray (⟨base.re, base.im⟩ : Pair Rational 1)
      (fun time => (curve.denominatorAt time).normSq) scalePositive values
    have turn := comparison.turn_of_positive_ray (⟨base.re, base.im⟩ : Pair Rational 1)
      (fun time => (curve.denominatorAt time).normSq) scalePositive values
    have endpoints := congrArg Turn.Lifted.direction comparison.traversal.initial_compose_turn
    rewrite [turn] at endpoints
    change Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction
      Turn.Direction.one = Turn.Direction.multiply comparison.traversal.positive
        comparison.traversal.terminal.direction Turn.Direction.one at endpoints
    rewrite [Turn.Direction.multiply_one, Turn.Direction.multiply_one] at endpoints
    rewrite [endpoints, Turn.Direction.branchCarry_of_not_before _ _
      (Turn.Direction.before_irrefl comparison.traversal.terminal.direction), zero,
      ite_eq_right (by decide : ¬ (0 : Rational) < 0), count]
    rfl
  · have original := based_parameter_crossings_positive prepared proper base nonzero coefficient positive
      defined points comparison
    rewrite [ite_eq_right positive.not_gt]
    omega0

/-- The original based-circle scan has the signed relative lift of its supplied actual endpoint product.

The product equation keeps the genuine initial and terminal sample rays
and the supplied relative ray. Whole-path circle geometry derives the
included-cut integer, with the negative parameter contributing minus one;
no endpoint-only winding assignment is accepted.
-/
public theorem parameter_turn_mul {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Canonical) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (relative : Turn.Direction (1 : Rational))
    (product : Turn.Direction.multiply comparison.traversal.positive
      comparison.traversal.initial.direction relative = comparison.traversal.terminal.direction) :
    comparison.traversal.turn = Turn.Lifted.compose
      (Turn.Lifted.positiveTurn comparison.traversal.positive relative)
      (Turn.Lifted.integerTurns comparison.traversal.positive (if coefficient < 0 then -1 else 0)) := by
  have count := parameter_crossings_mul prepared proper base nonzero coefficient defined points comparison
  apply Turn.Lifted.compose_left_cancel (Turn.Lifted.positiveTurn comparison.traversal.positive
    comparison.traversal.initial.direction)
  apply comparison.traversal.initial_compose_turn.trans
  apply Turn.Lifted.ext
  · change Turn.Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction
      Turn.Direction.one = Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction
        (Turn.Direction.multiply comparison.traversal.positive relative Turn.Direction.one)
    rewrite [Turn.Direction.multiply_one, Turn.Direction.multiply_one]
    exact product.symm
  · change 0 + comparison.traversal.crossings + Turn.Direction.carry comparison.traversal.positive
      comparison.traversal.terminal.direction Turn.Direction.one =
      0 + (0 + (if coefficient < 0 then (-1 : Int) else 0) + Turn.Direction.carry
        comparison.traversal.positive relative Turn.Direction.one) + Turn.Direction.carry
          comparison.traversal.positive comparison.traversal.initial.direction
          (Turn.Direction.multiply comparison.traversal.positive relative Turn.Direction.one)
    rewrite [Turn.Direction.carry_one_right, Turn.Direction.carry_one_right, Turn.Direction.multiply_one,
      Turn.Direction.carry_of_product comparison.traversal.positive comparison.traversal.initial.direction
        relative comparison.traversal.terminal.direction product.symm, count]
    omega0

/-- The retained based-circle endpoint samples multiply by the supplied original unit-relative endpoint ray.

The supplied relative direction reads the genuine unit-circle endpoint.
Original normalized-sample equations and the actual constant-base point
law derive the product equation; no new direction or sample is stored.
-/
public theorem parameter_product_mul {curve : Curve.RationalCurve} {start stop : Rational}
    (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Canonical) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = base * (circle 1).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational))
    (relative : Turn.Direction (1 : Rational))
    (relativeOriginal : relative.value = Turn.Direction.normalizedPair
      (⟨((circle 1).point (coefficient * (stop - start))).re,
        ((circle 1).point (coefficient * (stop - start))).im⟩ : Pair Rational 1)) :
    Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction relative =
      comparison.traversal.terminal.direction := by
  let first : Pair Rational 1 := ⟨base.re, base.im⟩
  let last : Pair Rational 1 := ⟨((circle 1).point (coefficient * (stop - start))).re,
    ((circle 1).point (coefficient * (stop - start))).im⟩
  have firstNonzero : first ≠ 0 := pair_nonzero base nonzero
  have lastNonzero : last ≠ 0 :=
    pair_nonzero ((circle 1).point (coefficient * (stop - start)))
      (unit_point_nonzero (coefficient * (stop - start)))
  have startEq : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have stopEq : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have firstPoint : curve.point comparison.interval.lower = base := by
    rewrite [startEq, points start (Basic.le_refl _) proper.le]
    have parameter : coefficient * (start - start) = 0 := by ring1
    rewrite [parameter, circle_point_zero, Gaussian.Basic.mul_one]
    rfl
  have lastPoint : curve.point comparison.interval.upper = base * (circle 1).point (coefficient * (stop - start)) :=
    (congrArg curve.point stopEq).trans (points stop proper.le (Basic.le_refl _))
  have sourceDomain : curve.denominatorAt comparison.interval.lower ≠ 0 := by
    rewrite [startEq]
    exact defined start (Basic.le_refl _) proper.le
  have targetDomain : curve.denominatorAt comparison.interval.upper ≠ 0 := by
    rewrite [stopEq]
    exact defined stop proper.le (Basic.le_refl _)
  have firstReading := (congrArg Turn.Direction.value comparison.traversal.initial.direction_eq).symm.trans
    (prepared.normalized_sample 1 _ comparison.traversal.initial sourceDomain)
  change comparison.traversal.initial.direction.value = Turn.Direction.normalizedPair
    (⟨(curve.point comparison.interval.lower).re, (curve.point comparison.interval.lower).im⟩ : Pair Rational 1)
    at firstReading
  rewrite [firstPoint] at firstReading
  have firstDirection : comparison.traversal.initial.direction = Turn.Direction.ofPair first firstNonzero :=
    Turn.Direction.ext firstReading
  have lastReading := (congrArg Turn.Direction.value comparison.traversal.terminal.direction_eq).symm.trans
    (prepared.normalized_sample 1 _ comparison.traversal.terminal targetDomain)
  change comparison.traversal.terminal.direction.value = Turn.Direction.normalizedPair
    (⟨(curve.point comparison.interval.upper).re, (curve.point comparison.interval.upper).im⟩ : Pair Rational 1)
    at lastReading
  rewrite [lastPoint] at lastReading
  have coordinates : (⟨(base * (circle 1).point (coefficient * (stop - start))).re,
      (base * (circle 1).point (coefficient * (stop - start))).im⟩ : Pair Rational 1) = first * last := by
    apply Pair.ext
    · dsimp only [first, last]
      rewrite [Gaussian.Basic.mul_re, Pair.mul_re]
      ring1
    · dsimp only [first, last]
      rewrite [Gaussian.Basic.mul_im, Pair.mul_im]
      rfl
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter comparison.traversal.positive
    first last firstNonzero lastNonzero
  have target : Turn.Direction.ofPair (first * last) productNonzero = comparison.traversal.terminal.direction :=
    Turn.Direction.ext (lastReading.trans (congrArg Turn.Direction.normalizedPair coordinates)).symm
  have actualRelative : relative = Turn.Direction.ofPair last lastNonzero := Turn.Direction.ext relativeOriginal
  exact (congrArg₂ (Turn.Direction.multiply comparison.traversal.positive) firstDirection actualRelative).trans
    ((Turn.Direction.ofPair_mul comparison.traversal.positive first last firstNonzero lastNonzero).trans target)

/-- The actual denominator-cleared velocity reads the same source numerator and retained derivative coefficients. -/
theorem tangent_value (base : Canonical) {curve : RationalCurve} (original : curve = circle base)
    (source : Differential curve) {start stop : Rational}
    (prepared : Turning.Prepared source.tangentCurve start stop) (time : Rational) :
    Turn.Path.value prepared.edge 1 time = Pair.scale ((time ^ 2 + 1) ^ 2)
      (⟨(base * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical)).re,
        (base * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical)).im⟩ : Pair Rational 1) := by
  cases original
  have denominator : Canonical.normSq (source.tangentCurve.denominatorAt time) = (time ^ 2 + 1) ^ 4 := by
    rewrite [source.tangentCurve_denominatorAt, circle_denominatorAt]
    dsimp only [Canonical.normSq]
    simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
    ring1
  have position : prepared.position 1 time =
      (⟨(source.tangent time).re, (source.tangent time).im⟩ : Pair Rational 1) :=
    congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
      (source.tangentCurve_point time)
  have actual := prepared.value_eq 1 time
    (source.tangentCurve_defined time (circle_denominator_ne base time))
  rewrite [denominator, position] at actual
  have cleared := tangent_denominator_square base source time
  have real := congrArg Gaussian.Basic.re cleared
  have imaginary := congrArg Gaussian.Basic.im cleared
  change (source.tangent time).re * ((time ^ 2 + 1) * (time ^ 2 + 1)) -
    (source.tangent time).im * 0 = base.re * (-(4 * time)) - base.im * (2 * (1 - time ^ 2)) at real
  change (source.tangent time).re * 0 + (source.tangent time).im * ((time ^ 2 + 1) * (time ^ 2 + 1)) =
    base.re * (2 * (1 - time ^ 2)) + base.im * (-(4 * time)) at imaginary
  have realCleared : (source.tangent time).re * (time ^ 2 + 1) ^ 2 =
      base.re * (-(4 * time)) - base.im * (2 * (1 - time ^ 2)) :=
    (show (source.tangent time).re * (time ^ 2 + 1) ^ 2 =
      (source.tangent time).re * ((time ^ 2 + 1) * (time ^ 2 + 1)) - (source.tangent time).im * 0 by ring1).trans real
  have imaginaryCleared : (source.tangent time).im * (time ^ 2 + 1) ^ 2 =
      base.re * (2 * (1 - time ^ 2)) + base.im * (-(4 * time)) :=
    (show (source.tangent time).im * (time ^ 2 + 1) ^ 2 =
      (source.tangent time).re * 0 +
        (source.tangent time).im * ((time ^ 2 + 1) * (time ^ 2 + 1)) by ring1).trans imaginary
  apply Pair.ext
  · change prepared.edge.realPart.eval time = _
    exact (congrArg Pair.re actual).trans
      ((show (time ^ 2 + 1) ^ 4 * (source.tangent time).re =
        (time ^ 2 + 1) ^ 2 * ((source.tangent time).re * (time ^ 2 + 1) ^ 2) by ring1).trans
          (congrArg (fun value : Rational => (time ^ 2 + 1) ^ 2 * value) realCleared))
  · change prepared.edge.imagPart.eval time = _
    exact (congrArg Pair.im actual).trans
      ((show (time ^ 2 + 1) ^ 4 * (source.tangent time).im =
        (time ^ 2 + 1) ^ 2 * ((source.tangent time).im * (time ^ 2 + 1) ^ 2) by ring1).trans
          (congrArg (fun value : Rational => (time ^ 2 + 1) ^ 2 * value) imaginaryCleared))

/-- The genuine velocity preparation retains its exact positive polynomial quadrance at every source parameter. -/
private theorem tangent_path_normSq (base : Canonical)
    {curve : RationalCurve} (original : curve = circle base) (source : Differential curve) {start stop : Rational}
    (prepared : Turning.Prepared source.tangentCurve start stop) (time : Rational) :
    prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
      4 * (1 + time ^ 2) ^ 6 * Canonical.normSq base := by
  change (Turn.Path.value prepared.edge 1 time).re ^ 2 + (Turn.Path.value prepared.edge 1 time).im ^ 2 = _
  rewrite [tangent_value base original source prepared time]
  dsimp only [Pair.scale, Canonical.normSq]
  simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  ring1

/-- The true velocity and acceleration give the same original circle kernel on the whole retained interval. -/
theorem tangent_pullback {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    {curve : RationalCurve} (original : curve = circle base)
    (source : Differential curve) (prepared : Turning.Prepared source.tangentCurve start stop)
    (interval : Interval.Bounds) : Turning.Pullback prepared kernel 1 interval := by
  cases original
  refine ⟨by decide, fun time _inside => source.tangentCurve_defined time (circle_denominator_ne base time),
    ?_, fun time _inside => kernel_defined time, ?_⟩
  · intro time _inside
    have nonzero : source.tangentCurve.point time ≠ 0 := by
      rewrite [source.tangentCurve_point]
      exact tangent_nonzero base baseNonzero source time
    exact pair_nonzero (source.tangentCurve.point time) nonzero
  · intro time _inside
    rewrite [kernel_eval]
    have actual := tangent_turning_pullback base baseNonzero source prepared.differential time
    have position : prepared.position 1 time =
        (⟨(source.tangent time).re, (source.tangent time).im⟩ : Pair Rational 1) :=
      congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1))
        (source.tangentCurve_point time)
    rewrite [position]
    exact congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate actual.symm

/-- Certify the actual velocity polynomial path from the same original source and supplied preparation.

The bound is four times the original base quadrance. Its all-parameter
proof uses the retained numerator and denominator tables; no proposed
cut crossing, winding or angular source reading is an input.
-/
def tangentClearance {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    {curve : RationalCurve} (original : curve = circle base) (source : Differential curve)
    (prepared : Turning.Prepared source.tangentCurve start stop) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate prepared.edge.realPart prepared.edge.imagPart interval where
  bound := 4 * Canonical.normSq base
  positive := Arithmetic.mul_pos_direct (by decide) (by
    have positive := Gaussian.Norm.Basic.normSq_pos baseNonzero
    rewrite [Gaussian.Norm.Basic.normSq_eq_canonical] at positive
    exact positive)
  lower := by
    intro time _inside
    rewrite [tangent_path_normSq base original source prepared time]
    have oneBound : (1 : Rational) ≤ 1 + time ^ 2 :=
      (show (1 : Rational) = 0 + 1 by ring1).trans_le
        ((Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1).trans_eq
          (show time ^ 2 + 1 = 1 + time ^ 2 by ring1))
    have powerBound := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) oneBound 6
    change (1 : Rational) ≤ (1 + time ^ 2) ^ 6 at powerBound
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct powerBound
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (Canonical.normSq_nonneg base))
    exact (show 4 * Canonical.normSq base = (4 * Canonical.normSq base) * 1 by ring1).trans_le
      (scaled.trans_eq (show (4 * Canonical.normSq base) * (1 + time ^ 2) ^ 6 =
        4 * (1 + time ^ 2) ^ 6 * Canonical.normSq base by ring1))

/-- The velocity clearance retains four times the same supplied original base quadrance. -/
theorem tangentClearance_bound {start stop : Rational} (base : Canonical) (baseNonzero : base ≠ 0)
    {curve : RationalCurve} (original : curve = circle base) (source : Differential curve)
    (prepared : Turning.Prepared source.tangentCurve start stop) (interval : Interval.Bounds) :
    (tangentClearance base baseNonzero original source prepared interval).bound = 4 * Canonical.normSq base := by
  rfl

end Purelib.RationalFunctions.Curve.Canonical.Circle
