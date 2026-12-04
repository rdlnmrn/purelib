module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step
public import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Substitution
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic.Path
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Independent turning scans of physical-time rotation steps

Original transport rotations retain a proper physical-time interval even
when their signed circle parameter is stationary. Genuine unit quadrance
and denominator bounds supply clearance for their actual polynomial edge;
the original scanner computes its own winding and lifted traversal.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane

/-- The original physical-time rotation denominator has the squared positive circle denominator quadrance. -/
theorem rotation_denominator_normSq (frozen start time : Rational) :
    ((rotation frozen start).denominatorAt time).normSq =
      (1 + (-frozen * (time - start) / 2) ^ 2) ^ 2 := by
  dsimp only [rotation]
  rewrite [RationalCurve.denominatorAt_precompose _ _ _ _ (parameter_eval frozen start time),
    Circle.circle_denominatorAt]
  dsimp only [Canonical.normSq]
  ring1

/-- Every original rotation denominator has quadrance at least one, for either frozen sign and zero. -/
theorem rotation_denominator_lower (frozen start time : Rational) :
    1 ≤ ((rotation frozen start).denominatorAt time).normSq := by
  rewrite [rotation_denominator_normSq]
  have lower : (1 : Rational) ≤ 1 + (-frozen * (time - start) / 2) ^ 2 :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.sq_nonneg_direct _))
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
  change 1 ≤ (1 + (-frozen * (time - start) / 2) ^ 2) ^ 2 at squared
  exact squared

namespace Values

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}

/-- Scan the retained original rotation on its actual physical-time interval from genuine curve clearance.

The supplied preparation owns the original rotation differential and
cleared polynomial edge. Unit point quadrance and the denominator bound
give positive whole-interval clearance, including a zero frozen parameter.
The original scanner retains its independently computed endpoint samples,
raw winding normalization, cut conventions and signed lift.
-/
def rotationComparison (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish) :
    Turn.Path.Winding.Comparison prepared.edge (1 : Rational) := by
  have edgeProper : prepared.edge.start < prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact proper
  let certificate := prepared.clearance ⟨prepared.edge.start, prepared.edge.stop, edgeProper.le⟩
    1 1 (by decide) (by decide)
    (fun time _ => by rewrite [values.rotation_eq]; exact rotation_defined frozen start time)
    (fun time _ => by rewrite [values.rotation_eq]; exact rotation_denominator_lower frozen start time)
    (fun time _ => by rewrite [values.rotation_eq, rotation_normSq]; exact Basic.le_refl 1)
  exact Turn.Path.Winding.Comparison.scan prepared.edge (by decide) edgeProper certificate

/-- The same retained physical rotation derives its supplied scan's signed geometric cut count.

Original point and domain laws identify the actual circle parameter on
the unchanged physical interval. The whole-cell geometric cover determines
the correction for every frozen sign, including zero; no raw reading or
source comparison is used to assign it.
-/
theorem rotation_crossings (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = if -frozen / 2 < 0 then -1 else 0 :=
  Circle.parameter_crossings prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact rotation_defined frozen start time)
    (fun time _ _ => by
      rewrite [values.rotation_eq, rotation_point]
      exact congrArg (Circle.circle 1).point (show -frozen * (time - start) / 2 =
        (-frozen / 2) * (time - start) by
          rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          ring1)) comparison

/-- The actual physical rotation retains the included initial ray in its original independent scan.

Genuine point and denominator laws identify the signed elapsed-time circle
parameter. The original endpoint normalization cache is retained unchanged.
-/
theorem rotation_initial_direction (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.initial.direction = Turn.Direction.one :=
  Circle.parameter_initial_direction prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact rotation_defined frozen start time)
    (fun time _ _ => by
      rewrite [values.rotation_eq, rotation_point]
      exact congrArg (Circle.circle 1).point (show -frozen * (time - start) / 2 =
        (-frozen / 2) * (time - start) by
          rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          ring1)) comparison

/-- The original physical rotation's complete signed lift retains its terminal ray and derived integer correction.

The law applies to every frozen sign and the stationary parameter. It
consumes the original path, independent comparison and endpoint caches;
the actual whole-cell geometry determines the correction.
-/
theorem rotation_turn (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.turn =
      Turn.Lifted.compose (Turn.Lifted.positiveTurn comparison.traversal.positive
        comparison.traversal.terminal.direction)
        (Turn.Lifted.integerTurns comparison.traversal.positive (if -frozen / 2 < 0 then -1 else 0)) :=
  Circle.parameter_turn prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact rotation_defined frozen start time)
    (fun time _ _ => by
      rewrite [values.rotation_eq, rotation_point]
      exact congrArg (Circle.circle 1).point (show -frozen * (time - start) / 2 =
        (-frozen / 2) * (time - start) by
          rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          ring1)) comparison

/-- The complete physical rotation lift has the same geometrically derived winding for every frozen coefficient.

Its included initial direction and retained terminal ray introduce no
additional integer carry. The original scan's whole-path cut geometry,
including zero exclusion and the stationary case, supplies the integer.
-/
theorem rotation_winding (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.turn.winding = if -frozen / 2 < 0 then -1 else 0 :=
  Circle.parameter_winding prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact rotation_defined frozen start time)
    (fun time _ _ => by
      rewrite [values.rotation_eq, rotation_point]
      exact congrArg (Circle.circle 1).point (show -frozen * (time - start) / 2 =
        (-frozen / 2) * (time - start) by
          rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          ring1)) comparison

end Values

section SmallWindow

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)

/-- A retained rotation's endpoint window controls every genuine physical-time parameter in that window. -/
theorem rotation_parameter_sq_le (frozen start finish time : Rational)
    (lower : start ≤ time) (upper : time ≤ finish)
    (bound : (-frozen * (finish - start) / 2) ^ 2 ≤ 1 / 9) :
    (-frozen * (time - start) / 2) ^ 2 ≤ 1 / 9 := by
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct lower)
    (Arithmetic.sub_le_sub_right_direct upper start) 2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct squared
    (Arithmetic.sq_nonneg_direct (-frozen / 2))
  have factor (span : Rational) :
      (-frozen / 2) ^ 2 * span ^ 2 = (-frozen * span / 2) ^ 2 := by
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [factor, factor] at scaled
  exact scaled.trans bound

namespace Values

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}

/-- The same cached rotation has a whole-window positive real pivot for either frozen sign and zero. -/
theorem rotation_real_lower (values : Values scale map initial frozen start) (finish time : Rational)
    (lower : start ≤ time) (upper : time ≤ finish)
    (bound : (-frozen * (finish - start) / 2) ^ 2 ≤ 1 / 9) :
    (4 / 5 : Rational) ≤ (values.rotation.point time).re := by
  rewrite [values.rotation_eq, rotation_point]
  exact Circle.point_real_lower _ (rotation_parameter_sq_le frozen start finish time lower upper bound)

/-- Both actual retained derivative banks give the unit-relative rotation's genuine signed angular coefficient.

The original stereographic tangent and quadrance-one identity justify the
quotient cancellation for every frozen sign. The supplied differential is
retained; no curve, derivative table, scanner or source programme is built.
-/
theorem rotation_turning (values : Values scale map initial frozen start)
    (circleDifferential : (Circle.circle 1).Differential)
    (differential : values.rotation.Differential) (time : Rational) :
    Turn.Differential.eta
      (⟨(values.rotation.point time).re, (values.rotation.point time).im⟩ :
        Pair Rational 1)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ =
        -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1) := by
  let position := values.rotation.point time
  let coefficient := -frozen / ((-frozen * (time - start) / 2) ^ 2 + 1)
  have positionOriginal : (Step.rotation frozen start).point time = position :=
    (congrArg (fun curve : RationalCurve => curve.point time) values.rotation_eq).symm
  have generator : differential.tangent time = (⟨0, coefficient⟩ : Canonical) * position :=
    (differential.cast_tangent values.rotation_eq time).symm.trans
      ((Step.rotation_tangent circleDifferential frozen start (differential.cast values.rotation_eq) time).trans
        (congrArg (fun point : Canonical => (⟨0, coefficient⟩ : Canonical) * point) positionOriginal))
  have norm : position.re * position.re + position.im * position.im = 1 := by
    change (values.rotation.point time).normSq = 1
    rewrite [values.rotation_eq]
    exact rotation_normSq frozen start time
  rewrite [generator]
  change (position.re * (0 * position.im + coefficient * position.re) -
    position.im * (0 * position.re - coefficient * position.im)) /
      (position.re * position.re + 1 * position.im * position.im) = coefficient
  have numerator (first last rate : Rational) :
      first * (0 * last + rate * first) - last * (0 * first - rate * last) =
        rate * (first * first + last * last) := by ring1
  rewrite [numerator, show position.re * position.re + 1 * position.im * position.im =
    position.re * position.re + position.im * position.im by ring1, norm,
    Fraction.Field.mul_one_direct,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide,
    Fraction.Field.mul_one_direct]
  rfl

/-- The actual prepared rotation reads its signed affine-width Cayley coefficient on the original unit cell.

The original curve, formal derivative cache and physical interval remain
indices. Its real width and genuine elapsed time determine the sign; no
source, output, observation or scan is constructed.
-/
theorem rotation_turningCoefficient (values : Values scale map initial frozen start) (finish : Rational)
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish)
    (circleDifferential : (Circle.circle 1).Differential) (time : Rational) :
    prepared.turningCoefficient 1 time =
      (⟨-frozen * (finish - start) /
        (1 + (frozen * (finish - start) * time / 2) ^ 2), 0⟩ : Canonical) := by
  let width := finish - start
  have actual := values.rotation_turning circleDifferential prepared.differential (start + width * time)
  change prepared.turningCoefficient 1 time = _
  dsimp only [RationalCurve.Turning.Prepared.turningCoefficient]
  change (⟨width * Turn.Differential.eta
    (⟨(values.rotation.point (start + width * time)).re,
      (values.rotation.point (start + width * time)).im⟩ : Pair Rational 1)
    ⟨(prepared.differential.tangent (start + width * time)).re,
      (prepared.differential.tangent (start + width * time)).im⟩, 0⟩ : Canonical) = _
  rewrite [actual]
  have squared : (-frozen * (start + width * time - start) / 2) ^ 2 =
      (frozen * width * time / 2) ^ 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [squared, show (frozen * width * time / 2) ^ 2 + 1 =
    1 + (frozen * width * time / 2) ^ 2 by ring1]
  apply Gaussian.Basic.ext
  · change width * (-frozen / (1 + (frozen * width * time / 2) ^ 2)) =
      -frozen * width / (1 + (frozen * width * time / 2) ^ 2)
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

/-- The original denominator clearing retains a quantitative real-coordinate floor on the same rotation preparation. -/
theorem rotation_pivot_lower (values : Values scale map initial frozen start) (finish time : Rational)
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish)
    (lower : start ≤ time) (upper : time ≤ finish)
    (bound : (-frozen * (finish - start) / 2) ^ 2 ≤ 1 / 9) :
    (4 / 5 : Rational) ≤ prepared.edge.realPart.eval time := by
  have position := values.rotation_real_lower finish time lower upper bound
  have denominator : 1 ≤ (values.rotation.denominatorAt time).normSq := by
    rewrite [values.rotation_eq]
    exact rotation_denominator_lower frozen start time
  have defined : values.rotation.denominatorAt time ≠ 0 := by
    rewrite [values.rotation_eq]
    exact rotation_defined frozen start time
  have reading := congrArg Pair.re (prepared.value_eq 1 time defined)
  change prepared.edge.realPart.eval time =
    (values.rotation.denominatorAt time).normSq * (values.rotation.point time).re at reading
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct denominator
    ((by decide : (0 : Rational) ≤ 4 / 5).trans position)
  exact position.trans ((show (values.rotation.point time).re =
    1 * (values.rotation.point time).re by ring1).trans_le (scaled.trans_eq reading.symm))

end Values

end SmallWindow

namespace Gram

/-- The actual original quadratic rotation denominator retains its squared positive real factor. -/
theorem rotation_denominator_normSq (determinant frozen start time : Rational) :
    ((rotation determinant frozen start).denominatorAt time).normSq =
      (1 + determinant * (-frozen * (time - start) / 2) ^ 2) ^ 2 := by
  dsimp only [rotation]
  rewrite [RationalCurve.denominatorAt_precompose _ _ _ _ (Step.parameter_eval frozen start time),
    Circle.quadratic_denominatorAt]
  dsimp only [Canonical.normSq]
  ring1

/-- Positive quadratic parameter gives the original rotation denominator quadrance its whole-time floor one. -/
theorem rotation_denominator_lower {determinant : Rational} (positive : 0 < determinant)
    (frozen start time : Rational) : 1 ≤ ((rotation determinant frozen start).denominatorAt time).normSq := by
  rewrite [rotation_denominator_normSq]
  have lower := Circle.quadratic_denominator_lower positive (-frozen * (time - start) / 2)
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) lower 2
  change 1 ≤ (1 + determinant * (-frozen * (time - start) / 2) ^ 2) ^ 2 at squared
  exact squared

end Gram

namespace Values

open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start determinant : Rational}

/-- The same indexed rotation reads its actual signed elapsed-time quadratic-circle point. -/
private theorem quadratic_points (values : Values scale map initial frozen start (Gram.rotation determinant))
    (time : Rational) : values.rotation.point time =
      (Circle.quadratic determinant).point ((-frozen / 2) * (time - start)) := by
  rewrite [values.rotation_eq, Gram.rotation_point]
  exact congrArg (Circle.quadratic determinant).point (by
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- The original indexed quadratic rotation has genuine nonzero coordinate pairs at every physical time. -/
theorem quadratic_nonzero (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) (time : Rational) :
    (⟨(values.rotation.point time).re, (values.rotation.point time).im⟩ : Pair Rational determinant) ≠ 0 := by
  rewrite [values.quadratic_points]
  exact Circle.quadratic_point_nonzero positive _

/-- Unit quadratic norm supplies an actual Euclidean point-quadrance floor for the same original rotation. -/
theorem quadratic_point_lower (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) (time : Rational) :
    1 / (determinant + 1) ≤ (values.rotation.point time).normSq := by
  have unit : (⟨(values.rotation.point time).re, (values.rotation.point time).im⟩ :
      Pair Rational determinant).norm = 1 := by
    rewrite [values.rotation_eq]
    exact Gram.rotation_norm positive frozen start time
  have lower := Pair.norm_le_scaled_square_sum positive.le
    (⟨(values.rotation.point time).re, (values.rotation.point time).im⟩ : Pair Rational determinant)
  rewrite [unit] at lower
  have factorPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide : (0 : Rational) ≤ 1)
  apply (Fraction.Order.Field.div_le_iff_pos factorPositive).mpr
  change 1 ≤ (determinant + 1) *
    ((values.rotation.point time).re ^ 2 + (values.rotation.point time).im ^ 2) at lower
  exact lower.trans_eq (by dsimp only [Canonical.normSq]; ring1)

/-- Genuine whole-time norms construct clearance for the same saved indexed rotation preparation.

The actual parameter may be any positive rational. No small real-pivot
window is required. The original unit quadratic norm and positive circle
denominator give a finite coordinate-square floor, including the stationary
coefficient; the original scanner can consume this certificate directly.
-/
def quadraticClearance (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish) :
    Certificate prepared.edge.realPart prepared.edge.imagPart
      ⟨prepared.edge.start, prepared.edge.stop,
        (prepared.edge_start.trans_lt (proper.trans_eq prepared.edge_stop.symm)).le⟩ :=
  prepared.clearance _ 1 (1 / (determinant + 1)) (by decide)
    (Fraction.Order.Field.div_pos_direct (by decide)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct positive (by decide : (0 : Rational) ≤ 1)))
    (fun time _ => by rewrite [values.rotation_eq]; exact Gram.rotation_defined positive frozen start time)
    (fun time _ => by rewrite [values.rotation_eq]; exact Gram.rotation_denominator_lower positive frozen start time)
    (fun time _ => values.quadratic_point_lower positive time)

/-- The same quadratic clearance retains its exact original finite lower bound. -/
theorem quadraticClearance_bound (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish) :
    (values.quadraticClearance positive prepared proper).bound = 1 / (determinant + 1) := by
  dsimp only [quadraticClearance]
  rewrite [prepared.clearance_bound]
  ring1

/-- The actual original indexed rotation scan derives its signed included-cut crossings from the whole curve. -/
theorem quadratic_crossings (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge determinant) :
    comparison.traversal.crossings = if -frozen / 2 < 0 then -1 else 0 :=
  Circle.quadratic_parameter_crossings positive prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact Gram.rotation_defined positive frozen start time)
    (fun time _ _ => values.quadratic_points time) comparison

/-- The original independent quadratic rotation sample starts at its actual included unit ray. -/
theorem quadratic_initial_direction (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge determinant) :
    comparison.traversal.initial.direction = Turn.Direction.one :=
  Circle.quadratic_parameter_initial_direction positive prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact Gram.rotation_defined positive frozen start time)
    (fun time _ _ => values.quadratic_points time) comparison

/-- The same saved quadratic rotation and scan retain the whole signed lift with the geometrically derived cut. -/
theorem quadratic_turn (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge determinant) :
    comparison.traversal.turn =
      Turn.Lifted.compose (Turn.Lifted.positiveTurn comparison.traversal.positive
        comparison.traversal.terminal.direction)
        (Turn.Lifted.integerTurns comparison.traversal.positive (if -frozen / 2 < 0 then -1 else 0)) :=
  Circle.quadratic_parameter_turn positive prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact Gram.rotation_defined positive frozen start time)
    (fun time _ _ => values.quadratic_points time) comparison

/-- The original indexed quadratic rotation's signed winding is computed by its retained whole-path geometry. -/
theorem quadratic_winding (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge determinant) :
    comparison.traversal.turn.winding = if -frozen / 2 < 0 then -1 else 0 :=
  Circle.quadratic_parameter_winding positive prepared proper (-frozen / 2)
    (fun time _ _ => by rewrite [values.rotation_eq]; exact Gram.rotation_defined positive frozen start time)
    (fun time _ _ => values.quadratic_points time) comparison

/-- The original raw index keeps both actual endpoint axis phases and four times the derived signed cut. -/
theorem quadratic_raw (positive : 0 < determinant)
    (values : Values scale map initial frozen start (Gram.rotation determinant)) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.rotation start finish) (proper : start < finish)
    (comparison : Turn.Path.Winding.Comparison prepared.edge determinant) :
    prepared.edge.doubledWinding = Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.stop -
      Turn.Path.Winding.quarterPhase prepared.edge prepared.edge.start +
      4 * (if -frozen / 2 < 0 then (-1 : Int) else 0) := by
  have original := comparison.raw_eq
  rewrite [values.quadratic_crossings positive prepared proper comparison] at original
  exact original

end Values

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable {scale : RationalFunction 2} {map : RationalMap} {initial frozen start : Rational}

/-- Squared floors for the original normalizer coordinates bound the retained physical product denominator.

The actual normalizer restriction and retained rotation are the two factors
of this same product. The floors concern their original coordinate tables;
no denominator sign or unit-size assumption is required.
-/
theorem physical_denominator_lower (values : Values scale map initial frozen start)
    (time firstFloor lastFloor : Rational)
    (firstNonnegative : 0 ≤ firstFloor) (lastNonnegative : 0 ≤ lastFloor)
    (firstBound : firstFloor ≤ (Step.normalizerMap scale map initial).x.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    (lastBound : lastFloor ≤ (Step.normalizerMap scale map initial).y.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) :
    firstFloor * lastFloor ≤ (values.curve.denominatorAt time).normSq := by
  have normalizer := values.normalizer.denominator_sq_lower time firstFloor lastFloor
    firstNonnegative lastNonnegative firstBound lastBound
  have rotation : 1 ≤ (values.rotation.denominatorAt time).normSq := by
    rewrite [values.rotation_eq]
    exact Step.rotation_denominator_lower frozen start time
  have product := Arithmetic.mul_le_mul_direct normalizer rotation
    (by decide : (0 : Rational) ≤ 1)
    ((Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative).trans normalizer)
  rewrite [values.curve_eq, RationalCurve.denominatorAt_mul, Canonical.normSq_mul]
  exact (Fraction.Field.mul_one_direct _).symm.le.trans product

/-- A true positive scale ceiling bounds the same physical vector quadrance from below.

The nonzero initial scalar keeps its original sign. The bound follows from
its retained metric quadrance, not from pointwise nonvanishing alone.
-/
theorem physical_point_lower (values : Values scale map initial frozen start)
    (time ceiling : Rational) (ceilingPositive : 0 < ceiling)
    (mapDefined : map.Defined ⟨time, 0⟩)
    (scaleDefined : scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (scalePositive : 0 < scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
    (scaleBound : scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≤ ceiling) :
    initial ^ 2 / ceiling ^ 2 ≤ (values.curve.point time).normSq := by
  have square := Arithmetic.pow_le_pow_direct scalePositive.le scaleBound 2
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct square
    (Canonical.normSq_nonneg (values.curve.point time))
  have original := values.quadrance time mapDefined scaleDefined (ne_of_gt scalePositive)
  have positive : 0 < ceiling ^ 2 :=
    (Arithmetic.mul_pos_direct ceilingPositive ceilingPositive).trans_eq (by ring1)
  apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
  exact (original.symm.le.trans enlarged).trans_eq (by ring1)

/-- Construct clearance of the supplied physical product preparation from its original factors and scale ceiling.

The preparation retains the supplied product Differential. Independent
squared normalizer-coordinate floors and a positive scale ceiling provide
uniform denominator and vector quadrance bounds on the same interval.
The initial scalar is nonzero with either sign. No winding, endpoint or
source-output conclusion is an input or a consequence of this certificate.
-/
def physicalClearance (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.curve start finish)
    (preparedOriginal : prepared.differential = values.differential)
    (interval : Interval.Bounds) (firstFloor lastFloor ceiling : Rational)
    (firstPositive : 0 < firstFloor) (lastPositive : 0 < lastFloor)
    (ceilingPositive : 0 < ceiling) (initialNonzero : initial ≠ 0)
    (mapDefined : ∀ time, interval.Contains time → map.Defined ⟨time, 0⟩)
    (scaleDefined : ∀ time, interval.Contains time →
      scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (scalePositive : ∀ time, interval.Contains time →
      0 < scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
    (scaleBound : ∀ time, interval.Contains time →
      scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≤ ceiling)
    (firstBound : ∀ time, interval.Contains time →
      firstFloor ≤ (Step.normalizerMap scale map initial).x.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    (lastBound : ∀ time, interval.Contains time →
      lastFloor ≤ (Step.normalizerMap scale map initial).y.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) :
    Certificate prepared.edge.realPart prepared.edge.imagPart interval := by
  have sameDifferential := preparedOriginal
  exact prepared.clearance interval (firstFloor * lastFloor) (initial ^ 2 / ceiling ^ 2)
    (Arithmetic.mul_pos_direct firstPositive lastPositive)
    (Fraction.Order.Field.div_pos_direct (Arithmetic.exact_rational_sq_pos initialNonzero)
      ((Arithmetic.mul_pos_direct ceilingPositive ceilingPositive).trans_eq (by ring1)))
    (fun time inside => values.defined time (mapDefined time inside) (scaleDefined time inside)
      (ne_of_gt (scalePositive time inside)))
    (fun time inside => values.physical_denominator_lower time firstFloor lastFloor
      firstPositive.le lastPositive.le (firstBound time inside) (lastBound time inside))
    (fun time inside => values.physical_point_lower time ceiling ceilingPositive
      (mapDefined time inside) (scaleDefined time inside) (scalePositive time inside) (scaleBound time inside))

/-- The physical-clearance constructor retains the complete original prepared certificate and its factor bounds. -/
theorem physicalClearance_original (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.curve start finish)
    (preparedOriginal : prepared.differential = values.differential)
    (interval : Interval.Bounds) (firstFloor lastFloor ceiling : Rational)
    (firstPositive : 0 < firstFloor) (lastPositive : 0 < lastFloor)
    (ceilingPositive : 0 < ceiling) (initialNonzero : initial ≠ 0)
    (mapDefined : ∀ time, interval.Contains time → map.Defined ⟨time, 0⟩)
    (scaleDefined : ∀ time, interval.Contains time →
      scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (scalePositive : ∀ time, interval.Contains time →
      0 < scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
    (scaleBound : ∀ time, interval.Contains time →
      scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≤ ceiling)
    (firstBound : ∀ time, interval.Contains time →
      firstFloor ≤ (Step.normalizerMap scale map initial).x.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    (lastBound : ∀ time, interval.Contains time →
      lastFloor ≤ (Step.normalizerMap scale map initial).y.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) :
    physicalClearance values prepared preparedOriginal interval firstFloor lastFloor ceiling firstPositive
      lastPositive ceilingPositive initialNonzero mapDefined scaleDefined scalePositive scaleBound firstBound
      lastBound =
    prepared.clearance interval (firstFloor * lastFloor) (initial ^ 2 / ceiling ^ 2)
    (Arithmetic.mul_pos_direct firstPositive lastPositive)
    (Fraction.Order.Field.div_pos_direct (Arithmetic.exact_rational_sq_pos initialNonzero)
      ((Arithmetic.mul_pos_direct ceilingPositive ceilingPositive).trans_eq (by ring1)))
    (fun time inside => values.defined time (mapDefined time inside) (scaleDefined time inside)
      (ne_of_gt (scalePositive time inside)))
    (fun time inside => values.physical_denominator_lower time firstFloor lastFloor
      firstPositive.le lastPositive.le (firstBound time inside) (lastBound time inside))
    (fun time inside => values.physical_point_lower time ceiling ceilingPositive
      (mapDefined time inside) (scaleDefined time inside) (scalePositive time inside) (scaleBound time
        inside)) := by rfl

/-- The physical certificate retains the squared denominator-floor product and the actual initial-scale payment. -/
theorem physicalClearance_bound (values : Values scale map initial frozen start) {finish : Rational}
    (prepared : RationalCurve.Turning.Prepared values.curve start finish)
    (preparedOriginal : prepared.differential = values.differential)
    (interval : Interval.Bounds) (firstFloor lastFloor ceiling : Rational)
    (firstPositive : 0 < firstFloor) (lastPositive : 0 < lastFloor)
    (ceilingPositive : 0 < ceiling) (initialNonzero : initial ≠ 0)
    (mapDefined : ∀ time, interval.Contains time → map.Defined ⟨time, 0⟩)
    (scaleDefined : ∀ time, interval.Contains time →
      scale.Defined (Point.environment (map.eval ⟨time, 0⟩)))
    (scalePositive : ∀ time, interval.Contains time →
      0 < scale.eval (Point.environment (map.eval ⟨time, 0⟩)))
    (scaleBound : ∀ time, interval.Contains time →
      scale.eval (Point.environment (map.eval ⟨time, 0⟩)) ≤ ceiling)
    (firstBound : ∀ time, interval.Contains time →
      firstFloor ≤ (Step.normalizerMap scale map initial).x.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    (lastBound : ∀ time, interval.Contains time →
      lastFloor ≤ (Step.normalizerMap scale map initial).y.denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) :
    (physicalClearance values prepared preparedOriginal interval firstFloor lastFloor ceiling firstPositive
      lastPositive ceilingPositive initialNonzero mapDefined scaleDefined scalePositive scaleBound firstBound
      lastBound).bound =
      (firstFloor * lastFloor) ^ 2 * (initial ^ 2 / ceiling ^ 2) := by
  rewrite [physicalClearance_original]
  exact prepared.clearance_bound _ _ _ _ _ _ _ _

end Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Values

end
