module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Product
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Rat.Sign.Jump
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Original quotient positions and independent polynomial comparisons

A retained rational-curve position can be a positive pointwise multiple of
a second original polynomial path. Its original denominator quadrance then
supplies the positive scale of its same cached cleared edge. Two independent
original comparisons consequently agree geometrically. Differential and
source-integral interpretations still require their own original pullbacks.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Turn.Path.Winding (Comparison)

variable {curve : RationalCurve} {start stop parameter : Rational}

/-- The retained cleared edge has the actual denominator-weighted scale of a supplied original polynomial position.

The supplied relation concerns the actual quotient point at the original
parameter. The same original denominator domain justifies the existing
cleared-edge readback; no curve, edge or sample is reconstructed.
-/
theorem value_eq_of_position_scale (prepared : Prepared curve start stop) (original : PolynomialEdge)
    (time factor : Rational) (defined : curve.denominatorAt time ≠ 0)
    (same : prepared.position parameter time = Pair.scale factor (Turn.Path.value original parameter time)) :
    Turn.Path.value prepared.edge parameter time =
      Pair.scale ((curve.denominatorAt time).normSq * factor) (Turn.Path.value original parameter time) :=
  (prepared.value_eq parameter time defined).trans
    ((congrArg (Pair.scale (curve.denominatorAt time).normSq) same).trans (Pair.scale_scale _ _ _))

/-- Positive original quotient-position scaling identifies both supplied cached endpoint directions.

The original curve denominator is nonzero on the same original interval.
Its actual positive quadrance times the physical speed supplies the cleared
path scale, preserving both independently retained endpoint normalizations.
-/
theorem directions_eq_of_position_scale (prepared : Prepared curve start stop) {original : PolynomialEdge}
    (first : Comparison original parameter) (second : Comparison prepared.edge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (defined : ∀ time, first.interval.Contains time → curve.denominatorAt time ≠ 0)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (same : ∀ time, first.interval.Contains time →
      prepared.position parameter time = Pair.scale (factor time) (Turn.Path.value original parameter time)) :
    second.traversal.initial.direction = first.traversal.initial.direction ∧
      second.traversal.terminal.direction = first.traversal.terminal.direction :=
  first.directions_eq_of_positive_scale second interval_eq
    (fun time => (curve.denominatorAt time).normSq * factor time)
    (fun time inside => Arithmetic.mul_pos_direct (prepared.scale_positive time (defined time inside))
      (positive time inside))
    (fun time inside => prepared.value_eq_of_position_scale original time _ (defined time inside) (same time inside))

/-- Both independently retained original comparisons have equal crossings when their actual positions are positive rays.

The actual quotient denominator remains nonzero throughout the supplied
original interval. Its positive quadrance is multiplied by the supplied
physical factor, and both original scan trees are consumed unchanged.
-/
theorem crossings_eq_of_position_scale (prepared : Prepared curve start stop) {original : PolynomialEdge}
    (first : Comparison original parameter) (second : Comparison prepared.edge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (defined : ∀ time, first.interval.Contains time → curve.denominatorAt time ≠ 0)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (same : ∀ time, first.interval.Contains time →
      prepared.position parameter time = Pair.scale (factor time) (Turn.Path.value original parameter time)) :
    second.traversal.crossings = first.traversal.crossings :=
  first.crossings_eq_of_positive_scale second interval_eq
    (fun time => (curve.denominatorAt time).normSq * factor time)
    (fun time inside => Arithmetic.mul_pos_direct (prepared.scale_positive time (defined time inside))
      (positive time inside))
    (fun time inside => prepared.value_eq_of_position_scale original time _ (defined time inside) (same time inside))

/-- Both original open raw readings agree under the actual quotient-position scale, with their original cut phases. -/
theorem raw_eq_of_position_scale (prepared : Prepared curve start stop) {original : PolynomialEdge}
    (first : Comparison original parameter) (second : Comparison prepared.edge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (defined : ∀ time, first.interval.Contains time → curve.denominatorAt time ≠ 0)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (same : ∀ time, first.interval.Contains time →
      prepared.position parameter time = Pair.scale (factor time) (Turn.Path.value original parameter time)) :
    prepared.edge.doubledWinding = original.doubledWinding :=
  first.raw_eq_of_positive_scale second interval_eq
    (fun time => (curve.denominatorAt time).normSq * factor time)
    (fun time inside => Arithmetic.mul_pos_direct (prepared.scale_positive time (defined time inside))
      (positive time inside))
    (fun time inside => prepared.value_eq_of_position_scale original time _ (defined time inside) (same time inside))

/-- The retained quotient-curve and original polynomial comparisons have the same genuine signed lifted turn. -/
theorem turn_eq_of_position_scale (prepared : Prepared curve start stop) {original : PolynomialEdge}
    (first : Comparison original parameter) (second : Comparison prepared.edge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (defined : ∀ time, first.interval.Contains time → curve.denominatorAt time ≠ 0)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (same : ∀ time, first.interval.Contains time →
      prepared.position parameter time = Pair.scale (factor time) (Turn.Path.value original parameter time)) :
    second.traversal.turn = first.traversal.turn :=
  first.turn_eq_of_positive_scale second interval_eq
    (fun time => (curve.denominatorAt time).normSq * factor time)
    (fun time inside => Arithmetic.mul_pos_direct (prepared.scale_positive time (defined time inside))
      (positive time inside))
    (fun time inside => prepared.value_eq_of_position_scale original time _ (defined time inside) (same time inside))

/-- Canonical multiplication reads the same two real coordinates in the unit quadratic parameter. -/
private theorem canonical_product (left right : Canonical) :
    (⟨(left * right).re, (left * right).im⟩ : Pair Rational 1) =
      (⟨left.re, left.im⟩ : Pair Rational 1) * ⟨right.re, right.im⟩ := by
  apply Pair.ext
  · change left.re * right.re - left.im * right.im = left.re * right.re - 1 * left.im * right.im
    ring1
  · rfl

/-- Constant complex multiplication preserves the genuine angular coefficient of both supplied differential banks.

The original source curve, target curve equation and both retained
preparations keep the same signed endpoints. Actual numerator scaling and
the formal derivative law supply the full position and tangent products;
only their common nonzero complex factor is cancelled. No scan, endpoint
phase or source-output equality is assumed.
-/
theorem turningCoefficient_scale (source : Prepared curve start stop)
    (factor : Canonical) {scaledCurve : RationalCurve}
    (target : Prepared scaledCurve start stop) (original : scaledCurve = curve.scale factor)
    (time : Rational) (factorNonzero : (⟨factor.re, factor.im⟩ : Pair Rational 1) ≠ 0)
    (positionNonzero : source.position 1 (start + (stop - start) * time) ≠ 0) :
    target.turningCoefficient 1 time = source.turningCoefficient 1 time := by
  cases original
  let parameter := start + (stop - start) * time
  have position := (congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational 1)) (curve.scale_point factor parameter)).trans
      (canonical_product factor (curve.point parameter))
  have tangent := (congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational 1))
      (source.differential.tangent_scale factor target.differential parameter)).trans
        (canonical_product factor (source.differential.tangent parameter))
  have scalar := Turn.Differential.multiply (by decide : (0 : Rational) < 1)
    (⟨factor.re, factor.im⟩ : Pair Rational 1) (source.position 1 parameter) (source.tangent 1 parameter)
    factorNonzero positionNonzero
  change target.position 1 parameter =
    (⟨factor.re, factor.im⟩ : Pair Rational 1) * source.position 1 parameter at position
  change target.tangent 1 parameter =
    (⟨factor.re, factor.im⟩ : Pair Rational 1) * source.tangent 1 parameter at tangent
  apply Purelib.Data.Gaussian.Basic.ext
  · change (stop - start) * Turn.Differential.eta (target.position 1 parameter) (target.tangent 1 parameter) =
      (stop - start) * Turn.Differential.eta (source.position 1 parameter) (source.tangent 1 parameter)
    exact congrArg (fun value : Rational => (stop - start) * value)
      ((congrArg₂ Turn.Differential.eta position tangent).trans scalar)
  · rfl

/-- Actual normalized first jets derive the signed turning pullback of two original preparations.

The constant nonzero quadratic multiplier and varying nonzero radial
clearing preserve the turning form. The radial derivative remains in the
actual tangent equation. The supplied parameter speed may be negative or
zero, and both original intervals retain their actual signed spans. No
curve, derivative bank, comparison, programme or endpoint is constructed.
-/
theorem turningCoefficient_pullback_of_scaled_tangent
    {targetCurve : RationalCurve} {initial terminal : Rational}
    (source : Prepared curve start stop) (target : Prepared targetCurve initial terminal)
    (positive : 0 < parameter) (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0)
    (time mapped speed clearing clearingRate : Rational) (clearingNonzero : clearing ≠ 0)
    (sourceNonzero : source.position parameter (start + (stop - start) * mapped) ≠ 0)
    (positionOriginal : target.position parameter (initial + (terminal - initial) * time) =
      Pair.scale clearing (factor * source.position parameter (start + (stop - start) * mapped)))
    (tangentOriginal :
      Pair.scale (terminal - initial) (target.tangent parameter (initial + (terminal - initial) * time)) =
        Pair.scale clearing
          (factor * Pair.scale ((stop - start) * speed)
            (source.tangent parameter (start + (stop - start) * mapped))) +
          Pair.scale clearingRate (factor * source.position parameter (start + (stop - start) * mapped))) :
    target.turningCoefficient parameter time =
      source.turningCoefficient parameter mapped * (⟨speed, 0⟩ : Canonical) := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive factor
    (source.position parameter (start + (stop - start) * mapped)) factorNonzero sourceNonzero
  have radial := Turn.Differential.scale_radial positive
    (factor * source.position parameter (start + (stop - start) * mapped))
    (factor * Pair.scale ((stop - start) * speed)
      (source.tangent parameter (start + (stop - start) * mapped)))
    productNonzero clearing clearingRate clearingNonzero
  rewrite [← positionOriginal, ← tangentOriginal] at radial
  have multiplied := Turn.Differential.multiply positive factor
    (source.position parameter (start + (stop - start) * mapped))
    (Pair.scale ((stop - start) * speed) (source.tangent parameter (start + (stop - start) * mapped)))
    factorNonzero sourceNonzero
  have targetRate := Turn.Differential.tangent_scale (terminal - initial)
    (target.position parameter (initial + (terminal - initial) * time))
    (target.tangent parameter (initial + (terminal - initial) * time))
  have sourceRate := Turn.Differential.tangent_scale ((stop - start) * speed)
    (source.position parameter (start + (stop - start) * mapped))
    (source.tangent parameter (start + (stop - start) * mapped))
  have actual := targetRate.symm.trans (radial.trans (multiplied.trans sourceRate))
  apply Purelib.Data.Gaussian.Basic.ext
  · change (terminal - initial) * _ = ((stop - start) * _) * speed - 0 * 0
    exact actual.trans (by ring1)
  · change 0 = _ * 0 + 0 * speed
    ring1

/-- Read the signed clock derivative of original unit preparations through their retained radial clearing.

The actual normalized source and target jets retain the selected clock,
its signed speed, and the radial derivative. The identity frame multiplier
leaves only that clock speed in the turning coefficient.
-/
theorem turningCoefficient_clock_of_unitJets {sourceCurve targetCurve : RationalCurve}
    (source : Prepared sourceCurve 0 1) (target : Prepared targetCurve 0 1)
    (positive : 0 < parameter) (time mapped speed clearing clearingRate : Rational)
    (clearingNonzero : clearing ≠ 0) (sourceNonzero : source.position parameter mapped ≠ 0)
    (positionOriginal : target.position parameter time = Pair.scale clearing (source.position parameter mapped))
    (tangentOriginal : target.tangent parameter time =
      Pair.scale clearing (Pair.scale speed (source.tangent parameter mapped)) +
      Pair.scale clearingRate (source.position parameter mapped)) :
    target.turningCoefficient parameter time =
      source.turningCoefficient parameter mapped * (⟨speed, 0⟩ : Canonical) := by
  have clock (u : Rational) : 0 + (1 - 0) * u = u := by ring1
  have span : (1 : Rational) - 0 = 1 := by decide
  have identity (value : Pair Rational parameter) : (1 : Pair Rational parameter) * value = value := by
    apply Pair.ext <;> simp only [Pair.mul_re, Pair.mul_im, Pair.one_re, Pair.one_im] <;> ring1
  have oneNonzero : (1 : Pair Rational parameter) ≠ 0 := by
    intro equal
    exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.re equal)
  apply source.turningCoefficient_pullback_of_scaled_tangent target positive 1 oneNonzero time
    mapped speed clearing clearingRate clearingNonzero
  · rewrite [clock]
    exact sourceNonzero
  · rewrite [clock, clock, identity]
    exact positionOriginal
  · rewrite [clock, clock, span, Purelib.Data.Rat.Fraction.Field.one_mul,
      Pair.scale_one, identity, identity]
    exact tangentOriginal

/-- A chart multiplier adds its angular coefficient to a field through their actual product jets.

All three preparations use the same unit parameter. A nonzero scalar
clearing and its full derivative remain in the target jet. The radial
term drops out of the turning form without a sign or winding assumption.
-/
theorem turningCoefficient_product_of_unitJets
    {phaseCurve sourceCurve targetCurve : RationalCurve}
    (phase : Prepared phaseCurve 0 1) (source : Prepared sourceCurve 0 1) (target : Prepared targetCurve 0 1)
    (positive : 0 < parameter) (time clearing clearingRate : Rational)
    (clearingNonzero : clearing ≠ 0)
    (phaseNonzero : phase.position parameter time ≠ 0) (sourceNonzero : source.position parameter time ≠ 0)
    (positionOriginal : target.position parameter time =
      Pair.scale clearing (phase.position parameter time * source.position parameter time))
    (tangentOriginal : target.tangent parameter time = Pair.scale clearing
      (phase.tangent parameter time * source.position parameter time +
        phase.position parameter time * source.tangent parameter time) +
      Pair.scale clearingRate (phase.position parameter time * source.position parameter time)) :
    target.turningCoefficient parameter time =
      phase.turningCoefficient parameter time + source.turningCoefficient parameter time := by
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive (phase.position parameter time)
    (source.position parameter time) phaseNonzero sourceNonzero
  have radial := Turn.Differential.scale_radial positive
    (phase.position parameter time * source.position parameter time)
    (phase.tangent parameter time * source.position parameter time +
      phase.position parameter time * source.tangent parameter time)
    productNonzero clearing clearingRate clearingNonzero
  have product := Turn.Differential.product_derivative positive
    (phase.position parameter time) (source.position parameter time)
    (phase.tangent parameter time) (source.tangent parameter time) phaseNonzero sourceNonzero
  rewrite [target.turningCoefficient_unit, phase.turningCoefficient_unit, source.turningCoefficient_unit]
  apply Purelib.Data.Gaussian.Basic.ext
  · exact (congrArg₂ Turn.Differential.eta positionOriginal tangentOriginal).trans (radial.trans product)
  · rfl

/-- The product of two rational curves adds their turning coefficients on the same unit clock. -/
theorem turningCoefficient_mul_unit {phaseCurve sourceCurve : RationalCurve}
    (phase : Prepared phaseCurve 0 1) (source : Prepared sourceCurve 0 1)
    (target : Prepared (phaseCurve.mul sourceCurve) 0 1) (time : Rational)
    (phaseDefined : phaseCurve.denominatorAt time ≠ 0) (sourceDefined : sourceCurve.denominatorAt time ≠ 0)
    (phaseNonzero : phaseCurve.point time ≠ 0) (sourceNonzero : sourceCurve.point time ≠ 0) :
    target.turningCoefficient 1 time = phase.turningCoefficient 1 time + source.turningCoefficient 1 time := by
  rewrite [target.turningCoefficient_unit, phase.turningCoefficient_unit, source.turningCoefficient_unit]
  apply Purelib.Data.Gaussian.Basic.ext
  · exact phase.differential.turning_mul source.differential target.differential time
      phaseDefined sourceDefined phaseNonzero sourceNonzero
  · rfl

/-- The two retained sample scales read the actual affine-position determinant with the original positive clearings. -/
private theorem affine_sample_determinant {time lastTime : Rational}
    (prepared : Prepared curve 0 1) (initial terminal : Pair Rational parameter)
    (first : Turn.Path.Sample prepared.edge parameter time)
    (last : Turn.Path.Sample prepared.edge parameter lastTime)
    (firstDefined : curve.denominatorAt time ≠ 0) (lastDefined : curve.denominatorAt lastTime ≠ 0)
    (firstPosition : prepared.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (lastPosition : prepared.position parameter lastTime =
      ⟨initial.re + lastTime * (terminal.re - initial.re), initial.im + lastTime * (terminal.im - initial.im)⟩) :
    (first.length * last.length) * Turn.Direction.cross first.direction last.direction =
      ((curve.denominatorAt time).normSq * (curve.denominatorAt lastTime).normSq) *
        (lastTime - time) * (initial.re * terminal.im - initial.im * terminal.re) := by
  have firstReading := first.source_eq.symm.trans ((prepared.value_eq parameter time firstDefined).trans
    (congrArg (Pair.scale (curve.denominatorAt time).normSq) firstPosition))
  have lastReading := last.source_eq.symm.trans ((prepared.value_eq parameter lastTime lastDefined).trans
    (congrArg (Pair.scale (curve.denominatorAt lastTime).normSq) lastPosition))
  have firstReal := congrArg Pair.re firstReading
  have firstImaginary := congrArg Pair.im firstReading
  have lastReal := congrArg Pair.re lastReading
  have lastImaginary := congrArg Pair.im lastReading
  change first.length * first.direction.value.re =
    (curve.denominatorAt time).normSq * (initial.re + time * (terminal.re - initial.re)) at firstReal
  change first.length * first.direction.value.im =
    (curve.denominatorAt time).normSq * (initial.im + time * (terminal.im - initial.im)) at firstImaginary
  change last.length * last.direction.value.re =
    (curve.denominatorAt lastTime).normSq * (initial.re + lastTime * (terminal.re - initial.re)) at lastReal
  change last.length * last.direction.value.im =
    (curve.denominatorAt lastTime).normSq * (initial.im + lastTime * (terminal.im - initial.im)) at lastImaginary
  calc
    _ = (first.length * first.direction.value.re) * (last.length * last.direction.value.im) -
        (first.length * first.direction.value.im) * (last.length * last.direction.value.re) := by
      dsimp only [Turn.Direction.cross]
      ring1
    _ = _ := by
      rewrite [firstReal, firstImaginary, lastReal, lastImaginary]
      ring1

/-- Positive affine endpoint orientation gives strict sample order on the same quotient path. -/
private theorem affine_sample_cross {time lastTime : Rational}
    (prepared : Prepared curve 0 1) (initial terminal : Pair Rational parameter)
    (first : Turn.Path.Sample prepared.edge parameter time)
    (last : Turn.Path.Sample prepared.edge parameter lastTime)
    (firstDefined : curve.denominatorAt time ≠ 0) (lastDefined : curve.denominatorAt lastTime ≠ 0)
    (firstPosition : prepared.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (lastPosition : prepared.position parameter lastTime =
      ⟨initial.re + lastTime * (terminal.re - initial.re), initial.im + lastTime * (terminal.im - initial.im)⟩)
    (ordered : time < lastTime) (oriented : 0 < initial.re * terminal.im - initial.im * terminal.re) :
    0 < Turn.Direction.cross first.direction last.direction := by
  have determinant := affine_sample_determinant prepared initial terminal first last firstDefined lastDefined
    firstPosition lastPosition
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (prepared.scale_positive time firstDefined)
        (prepared.scale_positive lastTime lastDefined)) (Arithmetic.sub_pos_direct ordered)) oriented
  have productPositive := positive.trans_eq determinant.symm
  exact Arithmetic.pos_of_mul_pos_right_direct productPositive
    (Arithmetic.mul_pos_direct first.positive last.positive).le

/-- Negative affine endpoint orientation gives strict reverse sample order on the same quotient path. -/
private theorem affine_sample_cross_reverse {time lastTime : Rational}
    (prepared : Prepared curve 0 1) (initial terminal : Pair Rational parameter)
    (first : Turn.Path.Sample prepared.edge parameter time)
    (last : Turn.Path.Sample prepared.edge parameter lastTime)
    (firstDefined : curve.denominatorAt time ≠ 0) (lastDefined : curve.denominatorAt lastTime ≠ 0)
    (firstPosition : prepared.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (lastPosition : prepared.position parameter lastTime =
      ⟨initial.re + lastTime * (terminal.re - initial.re), initial.im + lastTime * (terminal.im - initial.im)⟩)
    (ordered : time < lastTime) (oriented : initial.re * terminal.im - initial.im * terminal.re < 0) :
    0 < Turn.Direction.cross last.direction first.direction := by
  have determinant := affine_sample_determinant prepared initial terminal last first lastDefined firstDefined
    lastPosition firstPosition
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (prepared.scale_positive lastTime lastDefined)
      (prepared.scale_positive time firstDefined))
    (Arithmetic.mul_pos_of_neg_of_neg_direct (Arithmetic.sub_neg_direct ordered) oriented)
  have productPositive : 0 < (last.length * first.length) * Turn.Direction.cross last.direction first.direction := by
    apply positive.trans_eq
    exact (show ((curve.denominatorAt lastTime).normSq * (curve.denominatorAt time).normSq) *
      ((time - lastTime) * (initial.re * terminal.im - initial.im * terminal.re)) =
      ((curve.denominatorAt lastTime).normSq * (curve.denominatorAt time).normSq) *
        (time - lastTime) * (initial.re * terminal.im - initial.im * terminal.re) by ring1).trans determinant.symm
  exact Arithmetic.pos_of_mul_pos_right_direct productPositive
    (Arithmetic.mul_pos_direct last.positive first.positive).le

/-- The original quotient curve's strict affine sector determines its full retained positive turn. -/
private theorem turn_of_affine_position (prepared : Prepared curve 0 1)
    (initial terminal : Pair Rational parameter)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (positions : ∀ time, 0 ≤ time → time ≤ 1 → prepared.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (comparison : Comparison prepared.edge parameter)
    (oriented : 0 < initial.re * terminal.im - initial.im * terminal.re) :
    comparison.traversal.turn = Turn.Lifted.positiveTurn comparison.traversal.positive
      (Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction.conjugate
        comparison.traversal.terminal.direction) := by
  have startTime : comparison.interval.lower = 0 := comparison.start_eq.trans prepared.edge_start
  have stopTime : comparison.interval.upper = 1 := comparison.stop_eq.trans prepared.edge_stop
  have initialInside : 0 ≤ comparison.interval.lower ∧ comparison.interval.lower ≤ 1 := by
    rewrite [startTime]
    exact ⟨by decide, by decide⟩
  apply comparison.traversal.turn_of_sector
  · rewrite [startTime, stopTime]
    decide
  · intro firstTime lastTime first last firstInside lastInside ordered
    change comparison.interval.lower ≤ firstTime ∧ firstTime ≤ comparison.interval.upper at firstInside
    change comparison.interval.lower ≤ lastTime ∧ lastTime ≤ comparison.interval.upper at lastInside
    rewrite [startTime, stopTime] at firstInside lastInside
    have step := affine_sample_cross prepared initial terminal first last
      (defined firstTime firstInside.1 firstInside.2) (defined lastTime lastInside.1 lastInside.2)
      (positions firstTime firstInside.1 firstInside.2) (positions lastTime lastInside.1 lastInside.2) ordered oriented
    refine ⟨step, ?_⟩
    rcases lt_trichotomy firstTime 0 with negative | zero | positive
    · exact False.elim (negative.not_ge firstInside.1)
    · exact .inl (Turn.Path.Sample.direction_eq_of_value_eq first comparison.traversal.initial
        (congrArg (Turn.Path.value prepared.edge parameter) (zero.trans startTime.symm)))
    · have afterBase : comparison.interval.lower < firstTime := by rewrite [startTime]; exact positive
      exact .inr (.inl ⟨affine_sample_cross prepared initial terminal comparison.traversal.initial first
        (defined comparison.interval.lower initialInside.1 initialInside.2)
        (defined firstTime firstInside.1 firstInside.2)
        (positions comparison.interval.lower initialInside.1 initialInside.2)
        (positions firstTime firstInside.1 firstInside.2) afterBase oriented, step⟩)

/-- The original quotient curve's strict reverse affine sector retains its full negative endpoint turn. -/
private theorem turn_of_affine_position_reverse (prepared : Prepared curve 0 1)
    (initial terminal : Pair Rational parameter)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (positions : ∀ time, 0 ≤ time → time ≤ 1 → prepared.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (comparison : Comparison prepared.edge parameter)
    (oriented : initial.re * terminal.im - initial.im * terminal.re < 0) :
    comparison.traversal.turn = (Turn.Lifted.positiveTurn comparison.traversal.positive
      (Turn.Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction.conjugate
        comparison.traversal.initial.direction)).inverse := by
  have startTime : comparison.interval.lower = 0 := comparison.start_eq.trans prepared.edge_start
  have stopTime : comparison.interval.upper = 1 := comparison.stop_eq.trans prepared.edge_stop
  have terminalInside : 0 ≤ comparison.interval.upper ∧ comparison.interval.upper ≤ 1 := by
    rewrite [stopTime]
    exact ⟨by decide, by decide⟩
  apply comparison.traversal.turn_of_reverse_sector
  · rewrite [startTime, stopTime]
    decide
  · intro firstTime lastTime first last firstInside lastInside ordered
    change comparison.interval.lower ≤ firstTime ∧ firstTime ≤ comparison.interval.upper at firstInside
    change comparison.interval.lower ≤ lastTime ∧ lastTime ≤ comparison.interval.upper at lastInside
    rewrite [startTime, stopTime] at firstInside lastInside
    have step := affine_sample_cross_reverse prepared initial terminal first last
      (defined firstTime firstInside.1 firstInside.2) (defined lastTime lastInside.1 lastInside.2)
      (positions firstTime firstInside.1 firstInside.2) (positions lastTime lastInside.1 lastInside.2) ordered oriented
    refine ⟨step, ?_⟩
    rcases lt_trichotomy lastTime 1 with negative | zero | positive
    · have beforeBase : lastTime < comparison.interval.upper := by rewrite [stopTime]; exact negative
      exact .inr (.inl ⟨affine_sample_cross_reverse prepared initial terminal last comparison.traversal.terminal
        (defined lastTime lastInside.1 lastInside.2)
        (defined comparison.interval.upper terminalInside.1 terminalInside.2)
        (positions lastTime lastInside.1 lastInside.2)
        (positions comparison.interval.upper terminalInside.1 terminalInside.2) beforeBase oriented, step⟩)
    · exact .inl (Turn.Path.Sample.direction_eq_of_value_eq last comparison.traversal.terminal
        (congrArg (Turn.Path.value prepared.edge parameter) (zero.trans stopTime.symm)))
    · exact False.elim (positive.not_ge lastInside.2)

/-- A retained sample excludes zero in its actual defined quotient position. -/
private theorem sample_position_nonzero (prepared : Prepared curve start stop) (time : Rational)
    (sample : Turn.Path.Sample prepared.edge parameter time) (defined : curve.denominatorAt time ≠ 0) :
    prepared.position parameter time ≠ 0 := by
  intro zero
  apply sample.nonzero
  rewrite [prepared.value_eq parameter time defined, zero]
  apply Pair.ext <;> change _ * 0 = 0 <;> exact Purelib.Data.Rat.Fraction.Field.mul_zero_direct _

/-- Conjugation preserves the nonzero pair used by the original sample. -/
private theorem conjugate_nonzero (value : Pair Rational parameter) (nonzero : value ≠ 0) :
    value.conjugate ≠ 0 := by
  intro zero
  apply nonzero
  apply Pair.ext
  · have real := congrArg Pair.re zero
    change value.re = 0 at real
    exact real
  · have imaginary := congrArg Pair.im zero
    change -value.im = 0 at imaginary
    have opposite := congrArg (fun scalar : Rational => -scalar) imaginary
    change -(-value.im) = -(0 : Rational) at opposite
    rewrite [neg_neg, neg_zero] at opposite
    exact opposite

/-- The actual endpoint samples read the relative direction of their defined quotient positions. -/
private theorem relative_direction_position (prepared : Prepared curve start stop)
    (positive : 0 < parameter) (firstTime lastTime : Rational)
    (first : Turn.Path.Sample prepared.edge parameter firstTime)
    (last : Turn.Path.Sample prepared.edge parameter lastTime)
    (firstDefined : curve.denominatorAt firstTime ≠ 0) (lastDefined : curve.denominatorAt lastTime ≠ 0) :
    Turn.Direction.multiply positive first.direction.conjugate last.direction =
      Turn.Direction.ofPair
        ((prepared.position parameter firstTime).conjugate * prepared.position parameter lastTime)
        (Pair.mul_ne_zero_of_pos_parameter positive _ _
          (conjugate_nonzero _ (sample_position_nonzero prepared firstTime first firstDefined))
          (sample_position_nonzero prepared lastTime last lastDefined)) := by
  have firstNonzero := sample_position_nonzero prepared firstTime first firstDefined
  have lastNonzero := sample_position_nonzero prepared lastTime last lastDefined
  have nonzero := Pair.mul_ne_zero_of_pos_parameter positive _ _
    (conjugate_nonzero _ firstNonzero) lastNonzero
  have rawNonzero := Pair.mul_ne_zero_of_pos_parameter positive _ _
    (conjugate_nonzero _ first.nonzero) last.nonzero
  have product : (Turn.Path.value prepared.edge parameter firstTime).conjugate *
      Turn.Path.value prepared.edge parameter lastTime =
      Pair.scale ((curve.denominatorAt firstTime).normSq * (curve.denominatorAt lastTime).normSq)
        ((prepared.position parameter firstTime).conjugate * prepared.position parameter lastTime) := by
    rewrite [prepared.value_eq parameter firstTime firstDefined, prepared.value_eq parameter lastTime lastDefined]
    apply Pair.ext
    · change ((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).re) *
          ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).re) -
          parameter * -((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).im) *
            ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).im) =
        ((curve.denominatorAt firstTime).normSq * (curve.denominatorAt lastTime).normSq) *
          ((prepared.position parameter firstTime).re * (prepared.position parameter lastTime).re -
            parameter * -(prepared.position parameter firstTime).im * (prepared.position parameter lastTime).im)
      ring1
    · change ((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).re) *
          ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).im) +
          -((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).im) *
            ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).re) =
        ((curve.denominatorAt firstTime).normSq * (curve.denominatorAt lastTime).normSq) *
          ((prepared.position parameter firstTime).re * (prepared.position parameter lastTime).im +
            -(prepared.position parameter firstTime).im * (prepared.position parameter lastTime).re)
      ring1
  exact (first.relative_direction last positive rawNonzero).trans
    ((Turn.Direction.ext (congrArg Turn.Direction.normalizedPair product)).trans
      (Turn.Direction.ofPair_scale _
        (Arithmetic.mul_pos_direct (prepared.scale_positive firstTime firstDefined)
          (prepared.scale_positive lastTime lastDefined)) _ nonzero))

/-- Fixed multiplication, with optional reflection, transports the two original samples' relative endpoint direction. -/
private theorem relative_direction_similarity {otherCurve : RationalCurve}
    (source : Prepared curve 0 1) (target : Prepared otherCurve 0 1) (positive : 0 < parameter)
    {firstTime lastTime targetFirstTime targetLastTime : Rational}
    (first : Turn.Path.Sample source.edge parameter firstTime)
    (last : Turn.Path.Sample source.edge parameter lastTime)
    (targetFirst : Turn.Path.Sample target.edge parameter targetFirstTime)
    (targetLast : Turn.Path.Sample target.edge parameter targetLastTime)
    (firstDefined : curve.denominatorAt firstTime ≠ 0) (lastDefined : curve.denominatorAt lastTime ≠ 0)
    (targetFirstDefined : otherCurve.denominatorAt targetFirstTime ≠ 0)
    (targetLastDefined : otherCurve.denominatorAt targetLastTime ≠ 0)
    (factor : Pair Rational parameter) (factorNonzero : factor ≠ 0) (reflected : Bool)
    (firstPosition : target.position parameter targetFirstTime = factor *
      (if reflected then (source.position parameter firstTime).conjugate else source.position parameter firstTime))
    (lastPosition : target.position parameter targetLastTime = factor *
      (if reflected then (source.position parameter lastTime).conjugate else source.position parameter lastTime)) :
    Turn.Direction.multiply positive targetFirst.direction.conjugate targetLast.direction =
      if reflected then Turn.Direction.multiply positive last.direction.conjugate first.direction
      else Turn.Direction.multiply positive first.direction.conjugate last.direction := by
  have firstNonzero := sample_position_nonzero source firstTime first firstDefined
  have lastNonzero := sample_position_nonzero source lastTime last lastDefined
  have targetReading := relative_direction_position target positive targetFirstTime targetLastTime
    targetFirst targetLast targetFirstDefined targetLastDefined
  have sourceReading := relative_direction_position source positive firstTime lastTime
    first last firstDefined lastDefined
  have reverseReading := relative_direction_position source positive lastTime firstTime
    last first lastDefined firstDefined
  have factorPositive := Pair.norm_pos positive factor factorNonzero
  cases reflected
  · change target.position parameter targetFirstTime = factor * source.position parameter firstTime at firstPosition
    change target.position parameter targetLastTime = factor * source.position parameter lastTime at lastPosition
    have product : (target.position parameter targetFirstTime).conjugate *
        target.position parameter targetLastTime = Pair.scale factor.norm
        ((source.position parameter firstTime).conjugate * source.position parameter lastTime) := by
      rewrite [firstPosition, lastPosition]
      apply Pair.ext
      · change (factor.re * _ - parameter * factor.im * _) * (factor.re * _ - parameter * factor.im * _) -
          parameter * -(factor.re * _ + factor.im * _) * (factor.re * _ + factor.im * _) =
            (factor.re * factor.re + parameter * factor.im * factor.im) *
              ((source.position parameter firstTime).re * (source.position parameter lastTime).re -
                parameter * -(source.position parameter firstTime).im * (source.position parameter lastTime).im)
        ring1
      · change (factor.re * _ - parameter * factor.im * _) * (factor.re * _ + factor.im * _) +
          -(factor.re * _ + factor.im * _) * (factor.re * _ - parameter * factor.im * _) =
            (factor.re * factor.re + parameter * factor.im * factor.im) *
              ((source.position parameter firstTime).re * (source.position parameter lastTime).im +
                -(source.position parameter firstTime).im * (source.position parameter lastTime).re)
        ring1
    exact targetReading.trans ((Turn.Direction.ext (congrArg Turn.Direction.normalizedPair product)).trans
      ((Turn.Direction.ofPair_scale _ factorPositive _
        (Pair.mul_ne_zero_of_pos_parameter positive _ _ (conjugate_nonzero _ firstNonzero) lastNonzero)).trans
        sourceReading.symm))
  · change target.position parameter targetFirstTime =
      factor * (source.position parameter firstTime).conjugate at firstPosition
    change target.position parameter targetLastTime =
      factor * (source.position parameter lastTime).conjugate at lastPosition
    have product : (target.position parameter targetFirstTime).conjugate *
        target.position parameter targetLastTime = Pair.scale factor.norm
        ((source.position parameter lastTime).conjugate * source.position parameter firstTime) := by
      rewrite [firstPosition, lastPosition]
      apply Pair.ext
      · change (factor.re * _ - parameter * factor.im * -_) * (factor.re * _ - parameter * factor.im * -_) -
          parameter * -(factor.re * -_ + factor.im * _) * (factor.re * -_ + factor.im * _) =
            (factor.re * factor.re + parameter * factor.im * factor.im) *
              ((source.position parameter lastTime).re * (source.position parameter firstTime).re -
                parameter * -(source.position parameter lastTime).im * (source.position parameter firstTime).im)
        dsimp only [Pair.conjugate]
        ring1
      · change (factor.re * _ - parameter * factor.im * -_) * (factor.re * -_ + factor.im * _) +
          -(factor.re * -_ + factor.im * _) * (factor.re * _ - parameter * factor.im * -_) =
            (factor.re * factor.re + parameter * factor.im * factor.im) *
              ((source.position parameter lastTime).re * (source.position parameter firstTime).im +
                -(source.position parameter lastTime).im * (source.position parameter firstTime).re)
        dsimp only [Pair.conjugate]
        ring1
    exact targetReading.trans ((Turn.Direction.ext (congrArg Turn.Direction.normalizedPair product)).trans
      ((Turn.Direction.ofPair_scale _ factorPositive _
        (Pair.mul_ne_zero_of_pos_parameter positive _ _ (conjugate_nonzero _ lastNonzero) firstNonzero)).trans
        reverseReading.symm))

/-- A stationary defined quotient position has zero full turn on its original retained scan. -/
private theorem turn_of_stationary_position (prepared : Prepared curve 0 1)
    (point : Pair Rational parameter) (comparison : Comparison prepared.edge parameter)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (positions : ∀ time, 0 ≤ time → time ≤ 1 → prepared.position parameter time = point) :
    comparison.traversal.turn = Turn.Lifted.zero comparison.traversal.positive := by
  have startTime : comparison.interval.lower = 0 := comparison.start_eq.trans prepared.edge_start
  have stopTime : comparison.interval.upper = 1 := comparison.stop_eq.trans prepared.edge_stop
  apply comparison.turn_of_positive_ray point (fun time => (curve.denominatorAt time).normSq)
  · intro time inside
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
    rewrite [startTime, stopTime] at inside
    exact prepared.scale_positive time (defined time inside.1 inside.2)
  · intro time inside
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at inside
    rewrite [startTime, stopTime] at inside
    exact (prepared.value_eq parameter time (defined time inside.1 inside.2)).trans
      (congrArg (Pair.scale (curve.denominatorAt time).normSq) (positions time inside.1 inside.2))

/-- Fixed quadratic similarity or reflection takes the affine interpolation to the same endpoint interpolation. -/
private theorem similarity_affine (factor initial terminal : Pair Rational parameter) (reflected : Bool)
    (time : Rational) :
    factor * (if reflected then
      (⟨initial.re + time * (terminal.re - initial.re),
        initial.im + time * (terminal.im - initial.im)⟩ : Pair Rational parameter).conjugate
      else ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩) =
    ⟨(factor * (if reflected then initial.conjugate else initial)).re + time *
        ((factor * (if reflected then terminal.conjugate else terminal)).re -
          (factor * (if reflected then initial.conjugate else initial)).re),
      (factor * (if reflected then initial.conjugate else initial)).im + time *
        ((factor * (if reflected then terminal.conjugate else terminal)).im -
          (factor * (if reflected then initial.conjugate else initial)).im)⟩ := by
  cases reflected
  · change factor * (⟨initial.re + time * (terminal.re - initial.re),
        initial.im + time * (terminal.im - initial.im)⟩ : Pair Rational parameter) =
      ⟨(factor * initial).re + time * ((factor * terminal).re - (factor * initial).re),
        (factor * initial).im + time * ((factor * terminal).im - (factor * initial).im)⟩
    apply Pair.ext
    · change factor.re * (initial.re + time * (terminal.re - initial.re)) -
        parameter * factor.im * (initial.im + time * (terminal.im - initial.im)) =
        (factor.re * initial.re - parameter * factor.im * initial.im) + time *
          ((factor.re * terminal.re - parameter * factor.im * terminal.im) -
            (factor.re * initial.re - parameter * factor.im * initial.im))
      ring1
    · change factor.re * (initial.im + time * (terminal.im - initial.im)) +
        factor.im * (initial.re + time * (terminal.re - initial.re)) =
        (factor.re * initial.im + factor.im * initial.re) + time *
          ((factor.re * terminal.im + factor.im * terminal.re) -
            (factor.re * initial.im + factor.im * initial.re))
      ring1
  · change factor * (⟨initial.re + time * (terminal.re - initial.re),
        initial.im + time * (terminal.im - initial.im)⟩ : Pair Rational parameter).conjugate =
      ⟨(factor * initial.conjugate).re + time * ((factor * terminal.conjugate).re - (factor * initial.conjugate).re),
        (factor * initial.conjugate).im + time * ((factor * terminal.conjugate).im - (factor * initial.conjugate).im)⟩
    apply Pair.ext
    · change factor.re * (initial.re + time * (terminal.re - initial.re)) -
        parameter * factor.im * -(initial.im + time * (terminal.im - initial.im)) =
        (factor.re * initial.re - parameter * factor.im * -initial.im) + time *
          ((factor.re * terminal.re - parameter * factor.im * -terminal.im) -
            (factor.re * initial.re - parameter * factor.im * -initial.im))
      ring1
    · change factor.re * -(initial.im + time * (terminal.im - initial.im)) +
        factor.im * (initial.re + time * (terminal.re - initial.re)) =
        (factor.re * -initial.im + factor.im * initial.re) + time *
          ((factor.re * -terminal.im + factor.im * terminal.re) -
            (factor.re * -initial.im + factor.im * initial.re))
      ring1

/-- The same similarity norm gives the exact signed endpoint orientation, including reflection. -/
private theorem similarity_determinant (factor initial terminal : Pair Rational parameter) (reflected : Bool) :
    (factor * (if reflected then initial.conjugate else initial)).re *
        (factor * (if reflected then terminal.conjugate else terminal)).im -
      (factor * (if reflected then initial.conjugate else initial)).im *
        (factor * (if reflected then terminal.conjugate else terminal)).re =
      factor.norm * (if reflected then -(initial.re * terminal.im - initial.im * terminal.re)
        else initial.re * terminal.im - initial.im * terminal.re) := by
  cases reflected
  · change (factor.re * initial.re - parameter * factor.im * initial.im) *
        (factor.re * terminal.im + factor.im * terminal.re) -
      (factor.re * initial.im + factor.im * initial.re) *
        (factor.re * terminal.re - parameter * factor.im * terminal.im) =
      (factor.re * factor.re + parameter * factor.im * factor.im) *
        (initial.re * terminal.im - initial.im * terminal.re)
    ring1
  · change (factor.re * initial.re - parameter * factor.im * -initial.im) *
        (factor.re * -terminal.im + factor.im * terminal.re) -
      (factor.re * -initial.im + factor.im * initial.re) *
        (factor.re * terminal.re - parameter * factor.im * -terminal.im) =
      (factor.re * factor.re + parameter * factor.im * factor.im) *
        -(initial.re * terminal.im - initial.im * terminal.re)
    ring1

/-- Convert signed winding agreement into the crossing difference with both endpoint cuts. -/
private theorem affineSimilarityCrossings (reflected : Bool)
    (firstCrossings secondCrossings firstWinding secondWinding firstCut secondCut inverseCut : Int)
    (firstCount : firstCrossings = firstWinding + firstCut)
    (secondCount : secondCrossings = secondWinding + secondCut)
    (winding : secondWinding = (if reflected then -firstWinding - inverseCut else firstWinding)) :
    secondCrossings - (if reflected then -firstCrossings else firstCrossings) =
      secondCut - (if reflected then -firstCut else firstCut) -
        (if reflected then inverseCut else 0) := by
  cases reflected
  · change secondWinding = firstWinding at winding
    change secondCrossings - firstCrossings = secondCut - firstCut - 0
    omega0
  · change secondWinding = -firstWinding - inverseCut at winding
    change secondCrossings - -firstCrossings = secondCut - -firstCut - inverseCut
    omega0

/-- Two original scans of affine quotient positions retain their similarity turn and exact endpoint cut correction.

The source position has nonzero endpoint determinant or is stationary.
A fixed nonzero pair multiplies its whole actual position, optionally after
conjugation. Both original denominators stay defined throughout the unit
interval. Positive clearings and the original sector covers derive the
full-turn relation; the separate crossing equation retains both endpoint
branch carries and the inverse-lift carry in the reflected case.
-/
theorem affine_similarity_readings {otherCurve : RationalCurve}
    (source : Prepared curve 0 1) (target : Prepared otherCurve 0 1)
    (first : Comparison source.edge parameter) (second : Comparison target.edge parameter)
    (initial terminal factor : Pair Rational parameter) (factorNonzero : factor ≠ 0) (reflected : Bool)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → otherCurve.denominatorAt time ≠ 0)
    (positions : ∀ time, 0 ≤ time → time ≤ 1 → source.position parameter time =
      ⟨initial.re + time * (terminal.re - initial.re), initial.im + time * (terminal.im - initial.im)⟩)
    (multiple : ∀ time, 0 ≤ time → time ≤ 1 → target.position parameter time =
      factor * (if reflected then (source.position parameter time).conjugate else source.position parameter time))
    (supported : initial.re * terminal.im - initial.im * terminal.re ≠ 0 ∨ terminal = initial) :
    second.traversal.turn = (if reflected then first.traversal.turn.inverse else first.traversal.turn) ∧
      second.traversal.crossings -
          (if reflected then -first.traversal.crossings else first.traversal.crossings) =
        Turn.Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
          (if reflected then
            -Turn.Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction
          else Turn.Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction) -
          (if reflected then Turn.Direction.branchCarry first.traversal.turn.direction Turn.Direction.one else 0) := by
  let targetInitial := factor * (if reflected then initial.conjugate else initial)
  let targetTerminal := factor * (if reflected then terminal.conjugate else terminal)
  have targetPositions : ∀ time, 0 ≤ time → time ≤ 1 → target.position parameter time =
      ⟨targetInitial.re + time * (targetTerminal.re - targetInitial.re),
        targetInitial.im + time * (targetTerminal.im - targetInitial.im)⟩ := by
    intro time lower upper
    exact (multiple time lower upper).trans
      ((congrArg (fun point : Pair Rational parameter =>
        factor * (if reflected then point.conjugate else point)) (positions time lower upper)).trans
        (similarity_affine factor initial terminal reflected time))
  have firstStart : first.interval.lower = 0 := first.start_eq.trans source.edge_start
  have firstStop : first.interval.upper = 1 := first.stop_eq.trans source.edge_stop
  have secondStart : second.interval.lower = 0 := second.start_eq.trans target.edge_start
  have secondStop : second.interval.upper = 1 := second.stop_eq.trans target.edge_stop
  have firstLower : 0 ≤ first.interval.lower ∧ first.interval.lower ≤ 1 := by
    rewrite [firstStart]
    exact ⟨by decide, by decide⟩
  have firstUpper : 0 ≤ first.interval.upper ∧ first.interval.upper ≤ 1 := by
    rewrite [firstStop]
    exact ⟨by decide, by decide⟩
  have secondLower : 0 ≤ second.interval.lower ∧ second.interval.lower ≤ 1 := by
    rewrite [secondStart]
    exact ⟨by decide, by decide⟩
  have secondUpper : 0 ≤ second.interval.upper ∧ second.interval.upper ≤ 1 := by
    rewrite [secondStop]
    exact ⟨by decide, by decide⟩
  have initialMultiple : target.position parameter second.interval.lower = factor *
      (if reflected then (source.position parameter first.interval.lower).conjugate
        else source.position parameter first.interval.lower) := by
    rewrite [firstStart, secondStart]
    exact multiple 0 (by decide) (by decide)
  have terminalMultiple : target.position parameter second.interval.upper = factor *
      (if reflected then (source.position parameter first.interval.upper).conjugate
        else source.position parameter first.interval.upper) := by
    rewrite [firstStop, secondStop]
    exact multiple 1 (by decide) (by decide)
  have forward := relative_direction_similarity source target first.traversal.positive
    first.traversal.initial first.traversal.terminal second.traversal.initial second.traversal.terminal
    (sourceDefined _ firstLower.1 firstLower.2) (sourceDefined _ firstUpper.1 firstUpper.2)
    (targetDefined _ secondLower.1 secondLower.2) (targetDefined _ secondUpper.1 secondUpper.2)
    factor factorNonzero reflected initialMultiple terminalMultiple
  have reverse := relative_direction_similarity source target first.traversal.positive
    first.traversal.terminal first.traversal.initial second.traversal.terminal second.traversal.initial
    (sourceDefined _ firstUpper.1 firstUpper.2) (sourceDefined _ firstLower.1 firstLower.2)
    (targetDefined _ secondUpper.1 secondUpper.2) (targetDefined _ secondLower.1 secondLower.2)
    factor factorNonzero reflected terminalMultiple initialMultiple
  have targetOrientation := similarity_determinant factor initial terminal reflected
  have factorPositive := Pair.norm_pos first.traversal.positive factor factorNonzero
  have turn : second.traversal.turn =
      (if reflected then first.traversal.turn.inverse else first.traversal.turn) := by
    rcases supported with nonzero | stationary
    · rcases lt_trichotomy (initial.re * terminal.im - initial.im * terminal.re) 0 with negative | zero | positive
      · have sourceTurn :=
          turn_of_affine_position_reverse source initial terminal sourceDefined positions first negative
        cases reflected
        · have targetNegative : targetInitial.re * targetTerminal.im - targetInitial.im * targetTerminal.re < 0 :=
            targetOrientation.symm ▸ (Arithmetic.mul_neg_of_pos_of_neg_direct factorPositive negative)
          have targetTurn := turn_of_affine_position_reverse target targetInitial targetTerminal
            targetDefined targetPositions second targetNegative
          exact targetTurn.trans ((congrArg (fun direction =>
            (Turn.Lifted.positiveTurn first.traversal.positive direction).inverse) reverse).trans sourceTurn.symm)
        · have negPositive := Arithmetic.neg_lt_neg_direct negative
          change 0 < -(initial.re * terminal.im - initial.im * terminal.re) at negPositive
          have targetPositive : 0 < targetInitial.re * targetTerminal.im - targetInitial.im * targetTerminal.re :=
            (Arithmetic.mul_pos_direct factorPositive negPositive).trans_eq targetOrientation.symm
          have targetTurn := turn_of_affine_position target targetInitial targetTerminal
            targetDefined targetPositions second targetPositive
          exact targetTurn.trans ((congrArg (Turn.Lifted.positiveTurn first.traversal.positive) forward).trans
            ((Turn.Lifted.inverse_inverse _).symm.trans (congrArg Turn.Lifted.inverse sourceTurn).symm))
      · exact False.elim (nonzero zero)
      · have sourceTurn := turn_of_affine_position source initial terminal sourceDefined positions first positive
        cases reflected
        · have targetPositive : 0 < targetInitial.re * targetTerminal.im - targetInitial.im * targetTerminal.re :=
            (Arithmetic.mul_pos_direct factorPositive positive).trans_eq targetOrientation.symm
          have targetTurn := turn_of_affine_position target targetInitial targetTerminal
            targetDefined targetPositions second targetPositive
          exact targetTurn.trans ((congrArg (Turn.Lifted.positiveTurn first.traversal.positive) forward).trans
            sourceTurn.symm)
        · have negNegative := Arithmetic.neg_lt_neg_direct positive
          change -(initial.re * terminal.im - initial.im * terminal.re) < 0 at negNegative
          have targetNegative : targetInitial.re * targetTerminal.im - targetInitial.im * targetTerminal.re < 0 :=
            targetOrientation.symm ▸ (Arithmetic.mul_neg_of_pos_of_neg_direct factorPositive negNegative)
          have targetTurn := turn_of_affine_position_reverse target targetInitial targetTerminal
            targetDefined targetPositions second targetNegative
          exact targetTurn.trans ((congrArg (fun direction =>
            (Turn.Lifted.positiveTurn first.traversal.positive direction).inverse) reverse).trans
              (congrArg Turn.Lifted.inverse sourceTurn).symm)
    · have sourceStationary : ∀ time, 0 ≤ time → time ≤ 1 → source.position parameter time = initial := by
        intro time lower upper
        apply (positions time lower upper).trans
        rewrite [stationary]
        apply Pair.ext <;> change _ + time * (_ - _) = _ <;> ring1
      have targetStationary : ∀ time, 0 ≤ time → time ≤ 1 → target.position parameter time = targetInitial := by
        intro time lower upper
        exact (multiple time lower upper).trans
          (congrArg (fun point : Pair Rational parameter => factor *
            (if reflected then point.conjugate else point)) (sourceStationary time lower upper))
      have sourceTurn := turn_of_stationary_position source initial first sourceDefined sourceStationary
      have targetTurn := turn_of_stationary_position target targetInitial second targetDefined targetStationary
      cases reflected
      · exact targetTurn.trans sourceTurn.symm
      · exact targetTurn.trans ((Turn.Lifted.inverse_zero _).symm.trans
          (congrArg Turn.Lifted.inverse sourceTurn).symm)
  let sourceTurn := first.traversal.turn
  let targetTurn := second.traversal.turn
  let sourceCut := Turn.Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction
  let targetCut := Turn.Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction
  let inverseCut := Turn.Direction.branchCarry sourceTurn.direction Turn.Direction.one
  have windingReading (value : Turn.Lifted parameter) (useInverse : Bool) :
      (if useInverse then value.inverse else value).winding =
        (if useInverse then -value.winding - Turn.Direction.branchCarry value.direction Turn.Direction.one
          else value.winding) := by
    cases useInverse <;> rfl
  have winding : targetTurn.winding = (if reflected then -sourceTurn.winding - inverseCut else sourceTurn.winding) :=
    (congrArg Turn.Lifted.winding turn).trans (windingReading sourceTurn reflected)
  exact ⟨turn,
    affineSimilarityCrossings reflected first.traversal.crossings second.traversal.crossings
      sourceTurn.winding targetTurn.winding sourceCut targetCut inverseCut
      first.crossings_eq_winding_add_cut second.crossings_eq_winding_add_cut winding⟩

open Purelib.Data.Rat

/-- Three actual quotient positions derive the same independent scanned product turn and endpoint carries.

Each original denominator domain supplies its own positive clearing square.
Their true ratio transports the pointwise position product to the three
retained cleared edges in the same positive quadratic parameter. No scan,
normalization, endpoint sample or geometric observation is constructed.
-/
theorem quadratic_product_readings_of_positions
    {rightCurve imageCurve : RationalCurve} {rightStart rightStop imageStart imageStop : Rational}
    (leftPrepared : Prepared curve start stop) (rightPrepared : Prepared rightCurve rightStart rightStop)
    (imagePrepared : Prepared imageCurve imageStart imageStop)
    (left : Comparison leftPrepared.edge parameter) (right : Comparison rightPrepared.edge parameter)
    (image : Comparison imagePrepared.edge parameter)
    (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
    (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
    (leftDefined : ∀ time, left.interval.Contains time → curve.denominatorAt time ≠ 0)
    (rightDefined : ∀ time, left.interval.Contains time → rightCurve.denominatorAt time ≠ 0)
    (imageDefined : ∀ time, left.interval.Contains time → imageCurve.denominatorAt time ≠ 0)
    (positive : ∀ time, left.interval.Contains time → 0 < factor time)
    (positions : ∀ time, left.interval.Contains time → imagePrepared.position parameter time =
      Pair.scale (factor time)
        (leftPrepared.position parameter time * rightPrepared.position parameter time)) :
    Turn.Lifted.compose left.traversal.turn right.traversal.turn = image.traversal.turn ∧
      image.traversal.crossings = left.traversal.crossings + right.traversal.crossings +
        Turn.Direction.carry left.traversal.positive left.traversal.terminal.direction
          right.traversal.terminal.direction -
        Turn.Direction.carry left.traversal.positive left.traversal.initial.direction
          right.traversal.initial.direction := by
  let clearing := fun time => (imageCurve.denominatorAt time).normSq * factor time *
    ((curve.denominatorAt time).normSq * (rightCurve.denominatorAt time).normSq)⁻¹
  have denominatorPositive (time : Rational) (inside : left.interval.Contains time) :
      0 < (curve.denominatorAt time).normSq * (rightCurve.denominatorAt time).normSq :=
    Arithmetic.mul_pos_direct (leftPrepared.scale_positive time (leftDefined time inside))
      (rightPrepared.scale_positive time (rightDefined time inside))
  have clearingPositive (time : Rational) (inside : left.interval.Contains time) : 0 < clearing time :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (imagePrepared.scale_positive time (imageDefined time inside))
        (positive time inside)) (Field.inv_pos_direct (denominatorPositive time inside))
  have actual (time : Rational) (inside : left.interval.Contains time) :
      Turn.Path.value imagePrepared.edge parameter time = Pair.scale (clearing time)
        (Turn.Path.value leftPrepared.edge parameter time * Turn.Path.value rightPrepared.edge parameter time) := by
    rewrite [imagePrepared.value_eq parameter time (imageDefined time inside), positions time inside,
      leftPrepared.value_eq parameter time (leftDefined time inside),
      rightPrepared.value_eq parameter time (rightDefined time inside),
      Pair.scale_mul_scale, Pair.scale_scale, Pair.scale_scale]
    apply congrArg (fun amount : Rational => Pair.scale amount
      (leftPrepared.position parameter time * rightPrepared.position parameter time))
    dsimp only [clearing]
    exact ((Fraction.Field.mul_assoc _ _ _).trans
      ((congrArg (fun amount : Rational =>
        (imageCurve.denominatorAt time).normSq * factor time * amount)
        (Fraction.Field.inv_mul_cancel _ (denominatorPositive time inside).ne')).trans
          (Fraction.Field.mul_one_direct _))).symm
  exact ⟨left.quadratic_product_turn right image rightInterval imageInterval proper clearing clearingPositive actual,
    left.quadratic_product_crossings right image rightInterval imageInterval proper clearing clearingPositive actual⟩

open Purelib.Data.Rat

/-- Three original quotient preparations derive their retained reflected product readings from actual positions.

Each denominator stays defined on its genuine original interval, with the
source read at the actual reflected parameter. Their positive squared
clearings derive the coefficient ratio internally. All three original
comparisons, both endpoint carries and raw sign corrections remain intact;
the varying phase turn is retained without a new path or scanner.
-/
theorem quadratic_reflected_product_readings_of_positions
    {sourceCurve imageCurve : RationalCurve} {sourceStart sourceStop imageStart imageStop : Rational}
    (phasePrepared : Prepared curve start stop) (sourcePrepared : Prepared sourceCurve sourceStart sourceStop)
    (imagePrepared : Prepared imageCurve imageStart imageStop)
    (phase : Comparison phasePrepared.edge parameter) (source : Comparison sourcePrepared.edge parameter)
    (image : Comparison imagePrepared.edge parameter) (interval : phase.interval = image.interval)
    (proper : image.interval.lower < image.interval.upper) (origin : Rational)
    (initial : origin - image.interval.lower = source.interval.upper)
    (terminal : origin - image.interval.upper = source.interval.lower)
    (factor : Rational → Rational)
    (phaseDefined : ∀ time, image.interval.Contains time → curve.denominatorAt time ≠ 0)
    (sourceDefined : ∀ time, image.interval.Contains time → sourceCurve.denominatorAt (origin - time) ≠ 0)
    (imageDefined : ∀ time, image.interval.Contains time → imageCurve.denominatorAt time ≠ 0)
    (positive : ∀ time, image.interval.Contains time → 0 < factor time)
    (positions : ∀ time, image.interval.Contains time → imagePrepared.position parameter time =
      Pair.scale (factor time)
        (phasePrepared.position parameter time * sourcePrepared.position parameter (origin - time))) :
    image.traversal.turn = Turn.Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Turn.Direction.carry image.traversal.positive
          phase.traversal.terminal.direction source.traversal.initial.direction -
        Turn.Direction.carry image.traversal.positive
          phase.traversal.initial.direction source.traversal.terminal.direction ∧
      imagePrepared.edge.doubledWinding = phasePrepared.edge.doubledWinding - sourcePrepared.edge.doubledWinding -
        (Sign.Jump.signJump 1 (imagePrepared.edge.imagPart.eval image.interval.lower *
          (phasePrepared.edge.imagPart.eval image.interval.lower *
            sourcePrepared.edge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imagePrepared.edge.imagPart.eval image.interval.upper *
          (phasePrepared.edge.imagPart.eval image.interval.upper *
            sourcePrepared.edge.imagPart.eval source.interval.lower)) := by
  let clearing := fun time => (imageCurve.denominatorAt time).normSq * factor time *
    ((curve.denominatorAt time).normSq * (sourceCurve.denominatorAt (origin - time)).normSq)⁻¹
  have denominatorPositive (time : Rational) (inside : image.interval.Contains time) :
      0 < (curve.denominatorAt time).normSq * (sourceCurve.denominatorAt (origin - time)).normSq :=
    Arithmetic.mul_pos_direct (phasePrepared.scale_positive time (phaseDefined time inside))
      (sourcePrepared.scale_positive (origin - time) (sourceDefined time inside))
  have clearingPositive (time : Rational) (inside : image.interval.Contains time) : 0 < clearing time :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (imagePrepared.scale_positive time (imageDefined time inside))
        (positive time inside)) (Field.inv_pos_direct (denominatorPositive time inside))
  have actual (time : Rational) (inside : image.interval.Contains time) :
      Turn.Path.value imagePrepared.edge parameter time = Pair.scale (clearing time)
        (Turn.Path.value phasePrepared.edge parameter time *
          Turn.Path.value sourcePrepared.edge parameter (origin - time)) := by
    rewrite [imagePrepared.value_eq parameter time (imageDefined time inside), positions time inside,
      phasePrepared.value_eq parameter time (phaseDefined time inside),
      sourcePrepared.value_eq parameter (origin - time) (sourceDefined time inside),
      Pair.scale_mul_scale, Pair.scale_scale, Pair.scale_scale]
    apply congrArg (fun amount : Rational => Pair.scale amount
      (phasePrepared.position parameter time * sourcePrepared.position parameter (origin - time)))
    dsimp only [clearing]
    exact ((Fraction.Field.mul_assoc _ _ _).trans
      ((congrArg (fun amount : Rational => (imageCurve.denominatorAt time).normSq * factor time * amount)
        (Fraction.Field.inv_mul_cancel _ (denominatorPositive time inside).ne')).trans
          (Fraction.Field.mul_one_direct _))).symm
  exact phase.reflected_product_readings source image interval proper origin initial terminal
    clearing clearingPositive actual

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

end
