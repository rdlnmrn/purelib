module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Quadratic
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.Polynomial.Clearance.Pair.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cut
public import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.Ring

/-!
# Original quadratic circle polynomial paths

Each original preparation retains its actual denominator-cleared polynomial
edge. The original positive real denominator and unit quadratic norm give
its exact fourth-power norm and a uniform coordinate-square clearance.
Actual coordinate signs then determine the original geometric cover's cut
crossings independently of the raw Cauchy reading.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)

variable {parameter start stop : Rational}

/-- The original prepared primary polynomial edge has the fourth-power norm of its same original real denominator. -/
theorem quadratic_edge_norm (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) start stop) (time : Rational) :
    (Turn.Path.value prepared.edge parameter time).norm = (1 + parameter * time ^ 2) ^ 4 := by
  rewrite [prepared.value_eq parameter time (quadratic_defined positive time), Pair.norm_scale]
  have norm : (prepared.position parameter time).norm = 1 := quadratic_point_norm positive time
  rewrite [norm, quadratic_denominatorAt]
  change ((1 + parameter * time ^ 2) * (1 + parameter * time ^ 2) + 0 * 0) *
    ((1 + parameter * time ^ 2) * (1 + parameter * time ^ 2) + 0 * 0) * 1 = _
  ring1

/-- The complementary original prepared edge has the fourth-power norm of its actual complementary denominator. -/
theorem complementaryQuadratic_edge_norm (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (time : Rational) :
    (Turn.Path.value prepared.edge parameter time).norm = (time ^ 2 + parameter) ^ 4 := by
  rewrite [prepared.value_eq parameter time (complementaryQuadratic_defined positive time), Pair.norm_scale]
  have norm : (prepared.position parameter time).norm = 1 := complementaryQuadratic_point_norm positive time
  rewrite [norm, complementaryQuadratic_denominatorAt]
  change ((time ^ 2 + parameter) * (time ^ 2 + parameter) + 0 * 0) *
    ((time ^ 2 + parameter) * (time ^ 2 + parameter) + 0 * 0) * 1 = _
  ring1

/-- Construct the actual original primary path's uniform positive coordinate clearance from its original denominator
norm.

The retained bound is one divided by the original parameter plus one. The
whole-interval lower law reads the original prepared edge and uses the same
unit-norm and positive-denominator witnesses, without sampling signs.
-/
@[expose] def quadratic_clearance (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) start stop) (interval : Interval.Bounds) :
    Certificate prepared.edge.realPart prepared.edge.imagPart interval :=
  let bound := 1 / (parameter + 1)
  let scalePositive := Arithmetic.add_pos_of_nonneg_of_pos_direct positive.le (by decide : (0 : Rational) < 1)
  ⟨bound, Field.div_pos_direct (by decide) scalePositive, by
    intro time _
    have power := Arithmetic.pow_le_pow_direct (by decide : 0 ≤ (1 : Rational))
      (quadratic_denominator_lower positive time) 4
    have onePower : (1 : Rational) ^ 4 = 1 := by decide
    rewrite [onePower] at power
    have boundNorm := Pair.norm_le_scaled_square_sum positive.le (Turn.Path.value prepared.edge parameter time)
    rewrite [quadratic_edge_norm positive prepared time] at boundNorm
    apply (Field.div_le_iff_pos scalePositive).mpr
    have boundSquare := power.trans boundNorm
    change 1 ≤ (parameter + 1) * (prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2)
      at boundSquare
    exact boundSquare.trans_eq (by ring1)⟩

/-- Construct the complementary original path's uniform clearance from its same positive parameter and actual
denominator.

The bound is the fourth power of the retained parameter divided by parameter
plus one. The original edge and original whole-interval norm law determine
every lower bound; no global nonvanishing claim is inferred from samples.
-/
@[expose] def complementaryQuadratic_clearance (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (interval : Interval.Bounds) :
    Certificate prepared.edge.realPart prepared.edge.imagPart interval :=
  let bound := parameter ^ 4 / (parameter + 1)
  let scalePositive := Arithmetic.add_pos_of_nonneg_of_pos_direct positive.le (by decide : (0 : Rational) < 1)
  ⟨bound, Field.div_pos_direct (Arithmetic.pow_pos_direct positive 4) scalePositive, by
    intro time _
    have power := Arithmetic.pow_le_pow_direct positive.le (complementaryQuadratic_denominator_lower time) 4
    have boundNorm := Pair.norm_le_scaled_square_sum positive.le (Turn.Path.value prepared.edge parameter time)
    rewrite [complementaryQuadratic_edge_norm positive prepared time] at boundNorm
    apply (Field.div_le_iff_pos scalePositive).mpr
    have boundSquare := power.trans boundNorm
    change parameter ^ 4 ≤
      (parameter + 1) * (prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2) at boundSquare
    exact boundSquare.trans_eq (by ring1)⟩

/-- Read the exact retained original primary coordinate-clearance bound without recomputing any edge data. -/
theorem quadratic_clearance_bound (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) start stop) (interval : Interval.Bounds) :
    (quadratic_clearance positive prepared interval).bound = 1 / (parameter + 1) := rfl

/-- Read the same retained complementary bound through its original parameter and original preparation. -/
theorem complementaryQuadratic_clearance_bound (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (interval : Interval.Bounds) :
    (complementaryQuadratic_clearance positive prepared interval).bound = parameter ^ 4 / (parameter + 1) := rfl

/-- The actual original coordinate line reads the same retained rational parameter. -/
private theorem coordinate_line (time : Rational) :
    Purelib.Geometry.Rational.Affine.line 0 1 time = Gaussian.Cast.Path.ofCoordinate time := by
  dsimp only [Purelib.Geometry.Rational.Affine.line]
  rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.zero_add]
  rfl

/-- The actual original primary polynomial imaginary coordinate is twice time times its original real denominator. -/
theorem quadratic_edge_imaginary (prepared : Turning.Prepared (quadratic parameter) start stop) (time : Rational) :
    prepared.edge.imagPart.eval time = 2 * time * (1 + parameter * time ^ 2) := by
  rewrite [prepared.edge_eq]
  change (Path.Polynomial.quotientPathImag _ _ 0 1).eval time = _
  rewrite [Path.Polynomial.eval_quotientPathImag, coordinate_line]
  change ((quadratic parameter).numeratorAt time).im * ((quadratic parameter).denominatorAt time).re -
    ((quadratic parameter).numeratorAt time).re * ((quadratic parameter).denominatorAt time).im = _
  rewrite [quadratic_numeratorAt, quadratic_denominatorAt]
  change 2 * time * (1 + parameter * time ^ 2) - (1 - parameter * time ^ 2) * 0 = _
  ring1

/-- The complementary original imaginary table retains the same negative time sign and its actual positive
denominator. -/
theorem complementaryQuadratic_edge_imaginary
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (time : Rational) :
    prepared.edge.imagPart.eval time = -(2 * time) * (time ^ 2 + parameter) := by
  rewrite [prepared.edge_eq]
  change (Path.Polynomial.quotientPathImag _ _ 0 1).eval time = _
  rewrite [Path.Polynomial.eval_quotientPathImag, coordinate_line]
  change ((complementaryQuadratic parameter).numeratorAt time).im *
      ((complementaryQuadratic parameter).denominatorAt time).re -
    ((complementaryQuadratic parameter).numeratorAt time).re *
      ((complementaryQuadratic parameter).denominatorAt time).im = _
  rewrite [complementaryQuadratic_numeratorAt, complementaryQuadratic_denominatorAt]
  change -(2 * time) * (time ^ 2 + parameter) - (time ^ 2 - parameter) * 0 = _
  ring1

/-- The actual original primary polynomial cut lies on the positive real axis with value one. -/
theorem quadratic_edge_cut (prepared : Turning.Prepared (quadratic parameter) start stop) :
    prepared.edge.realPart.eval 0 = 1 := by
  rewrite [prepared.edge_eq]
  change (Path.Polynomial.quotientPathReal _ _ 0 1).eval 0 = _
  rewrite [Path.Polynomial.eval_quotientPathReal, coordinate_line]
  change ((quadratic parameter).numeratorAt 0).re * ((quadratic parameter).denominatorAt 0).re +
    ((quadratic parameter).numeratorAt 0).im * ((quadratic parameter).denominatorAt 0).im = _
  rewrite [quadratic_numeratorAt, quadratic_denominatorAt]
  change (1 - parameter * 0 ^ 2) * (1 + parameter * 0 ^ 2) + (2 * 0) * 0 = (1 : Rational)
  ring1

/-- The complementary original polynomial cut lies on its actual negative real axis with value minus parameter
squared. -/
theorem complementaryQuadratic_edge_cut (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) :
    prepared.edge.realPart.eval 0 = -(parameter ^ 2) := by
  rewrite [prepared.edge_eq]
  change (Path.Polynomial.quotientPathReal _ _ 0 1).eval 0 = _
  rewrite [Path.Polynomial.eval_quotientPathReal, coordinate_line]
  change ((complementaryQuadratic parameter).numeratorAt 0).re *
      ((complementaryQuadratic parameter).denominatorAt 0).re +
    ((complementaryQuadratic parameter).numeratorAt 0).im *
      ((complementaryQuadratic parameter).denominatorAt 0).im = _
  rewrite [complementaryQuadratic_numeratorAt, complementaryQuadratic_denominatorAt]
  change (0 ^ 2 - parameter) * (0 ^ 2 + parameter) + (-(2 * 0)) * 0 = -(parameter ^ 2)
  ring1

/-- The actual primary edge has the original increasing imaginary cut sign at every original rational parameter. -/
theorem quadratic_edge_sign (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) start stop) (time : Rational) :
    Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Turn.Path.cutSign false 0 time := by
  rewrite [quadratic_edge_imaginary]
  have factorPositive := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2)
    (quadratic_denominator_pos positive time)
  have coordinate : 2 * time * (1 + parameter * time ^ 2) = (2 * (1 + parameter * time ^ 2)) * time := by ring1
  rewrite [coordinate, ofCoordinate_mul_pos_left _ _ factorPositive]
  change Sign.ofCoordinate time = Sign.ofCoordinate (time - 0)
  have subtractZero : time - 0 = time := by ring1
  exact congrArg Sign.ofCoordinate subtractZero.symm

/-- The actual complementary edge has the original decreasing imaginary sign through the same retained zero cut. -/
theorem complementaryQuadratic_edge_sign (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) start stop) (time : Rational) :
    Sign.ofCoordinate (prepared.edge.imagPart.eval time) = Turn.Path.cutSign true 0 time := by
  rewrite [complementaryQuadratic_edge_imaginary]
  have factorPositive := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2)
    (complementaryQuadratic_denominator_pos positive time)
  have coordinate : -(2 * time) * (time ^ 2 + parameter) = (2 * (time ^ 2 + parameter)) * (-time) := by ring1
  rewrite [coordinate, ofCoordinate_mul_pos_left _ _ factorPositive]
  change Sign.ofCoordinate (-time) = Sign.ofCoordinate (-(time - 0))
  have subtractZero : time - 0 = time := by ring1
  exact congrArg (fun value => Sign.ofCoordinate (-value)) subtractZero.symm

/-- The independently retained primary comparison counts one crossing of its actual positive real cut.

The whole-cell cover supplies the crossing cache. Its actual imaginary signs
and original endpoints determine that count without reading the raw index.
-/
theorem quadratic_crossings (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = 1 := by
  have count := comparison.traversal.cover.crossings_of_positiveCut false 0
    (fun time _ => quadratic_edge_sign positive prepared time)
    (by rewrite [quadratic_edge_cut prepared]; decide)
  have lower : comparison.interval.lower = -1 := comparison.start_eq.trans (by
    rewrite [prepared.edge_eq]
    rfl)
  have upper : comparison.interval.upper = 1 := comparison.stop_eq.trans (by
    rewrite [prepared.edge_eq]
    rfl)
  rewrite [lower, upper, quadratic_edge_sign positive prepared, quadratic_edge_sign positive prepared] at count
  have endpoints : Purelib.Data.Sign.Pair.Cut.lowerIndicator (Turn.Path.cutSign false 0 (-1)) -
      Purelib.Data.Sign.Pair.Cut.lowerIndicator (Turn.Path.cutSign false 0 1) = 1 := by decide
  exact comparison.traversal.crossings_eq.trans (count.trans endpoints)

/-- The original complementary comparison counts no positive-real-cut crossing at its actual negative-axis cut.

The same retained whole-cell cover and decreasing imaginary sign relation
exclude any positive-axis crossing. No proposed winding is an input.
-/
theorem complementaryQuadratic_crossings (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = 0 := by
  have negative : prepared.edge.realPart.eval 0 < 0 := by
    rewrite [complementaryQuadratic_edge_cut prepared]
    have opposite := Arithmetic.neg_lt_neg_direct (Arithmetic.pow_pos_direct positive 2)
    have zero : -(0 : Rational) = 0 := by decide
    rewrite [zero] at opposite
    exact opposite
  exact comparison.traversal.crossings_eq.trans
    (comparison.traversal.cover.crossings_of_negativeCut true 0
      (fun time _ => complementaryQuadratic_edge_sign positive prepared time) negative)

/-- Construct the original primary path comparison from its same preparation and whole-interval clearance.

The original scanner computes and retains every certified cell before the
geometric traversal is formed. Neither a winding integer nor a raw reading
is supplied to the constructor.
-/
@[expose] def quadratic_comparison (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) (-1) 1) :
    Turn.Path.Winding.Comparison prepared.edge parameter :=
  let proper : prepared.edge.start < prepared.edge.stop := by
    rewrite [prepared.edge_eq]
    change (-1 : Rational) < 1
    decide
  let clearance := quadratic_clearance positive prepared ⟨prepared.edge.start, prepared.edge.stop, proper.le⟩
  Turn.Path.Winding.Comparison.ofClearance prepared.edge positive proper clearance

/-- Construct the complementary original comparison from its exact preparation and positive whole-path clearance. -/
@[expose] def complementaryQuadratic_comparison (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) (-1) 1) :
    Turn.Path.Winding.Comparison prepared.edge parameter :=
  let proper : prepared.edge.start < prepared.edge.stop := by
    rewrite [prepared.edge_eq]
    change (-1 : Rational) < 1
    decide
  let clearance := complementaryQuadratic_clearance positive prepared
    ⟨prepared.edge.start, prepared.edge.stop, proper.le⟩
  Turn.Path.Winding.Comparison.ofClearance prepared.edge positive proper clearance

/-- Adopt the original primary comparison and its checked actual differential pullback without recomputing either
path or derivative data. -/
@[expose] def quadratic_reduction (positive : 0 < parameter)
    (prepared : Turning.Prepared (quadratic parameter) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    Turning.Reduction prepared (quadraticKernel parameter) parameter :=
  Turning.Reduction.ofComparison comparison (quadratic_pullback positive prepared comparison.interval)

/-- Adopt the same original complementary comparison with its distinct actual rational turning-form expression. -/
@[expose] def complementaryQuadratic_reduction (positive : 0 < parameter)
    (prepared : Turning.Prepared (complementaryQuadratic parameter) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    Turning.Reduction prepared (complementaryQuadraticKernel parameter) parameter :=
  Turning.Reduction.ofComparison comparison (complementaryQuadratic_pullback positive prepared comparison.interval)

variable {primary : Turning.Prepared (quadratic parameter) (-1) 1}
variable {complementary : Turning.Prepared (complementaryQuadratic parameter) (-1) 1}

/-- The actual primary and complementary retained reductions meet at their original common quotient-curve point. -/
theorem quadratic_reduction_meeting (first : Turning.Reduction primary (quadraticKernel parameter) parameter)
    (second : Turning.Reduction complementary (complementaryQuadraticKernel parameter) parameter) :
    (quadratic parameter).point first.1.interval.upper =
      (complementaryQuadratic parameter).point second.1.interval.lower := by
  rewrite [first.1.stop_eq, second.1.start_eq, primary.edge_eq, complementary.edge_eq]
  exact (quadratic_meetings parameter).1

/-- The original two-arc reductions close at their same original primary source point. -/
theorem quadratic_reduction_closed (first : Turning.Reduction primary (quadraticKernel parameter) parameter)
    (second : Turning.Reduction complementary (complementaryQuadraticKernel parameter) parameter) :
    (complementaryQuadratic parameter).point second.1.interval.upper =
      (quadratic parameter).point first.1.interval.lower := by
  rewrite [second.1.stop_eq, first.1.start_eq, complementary.edge_eq, primary.edge_eq]
  exact (quadratic_meetings parameter).2

/-- Join the two actual original reductions, adopting their retained comparisons and differential caches.

The existing join owner retains the proved actual quotient-curve meeting and
computes the composed turn and raw sum once. This formal differential and
geometric reduction makes no assertion about an analytic integral.
-/
@[expose] def quadratic_join (first : Turning.Reduction primary (quadraticKernel parameter) parameter)
    (second : Turning.Reduction complementary (complementaryQuadraticKernel parameter) parameter) :
    Turning.Join first second :=
  Turning.Join.ofMeeting first second (quadratic_reduction_meeting first second)

/-- The same original geometric covers independently determine one full turn of the actual positive-parameter
quadratic circle. -/
theorem quadratic_join_turn (positive : 0 < parameter)
    (first : Turning.Reduction primary (quadraticKernel parameter) parameter)
    (second : Turning.Reduction complementary (complementaryQuadraticKernel parameter) parameter) :
    (quadratic_join first second).turn = Turn.Lifted.fullTurn positive := by
  rewrite [(quadratic_join first second).turn_of_closed (quadratic_reduction_closed first second)]
  change Turn.Lifted.integerTurns _ (first.1.traversal.crossings + second.1.traversal.crossings) = _
  rewrite [quadratic_crossings positive primary first.1,
    complementaryQuadratic_crossings positive complementary second.1]
  rfl

/-- The original joined raw reading is four, retaining its actual endpoint phases and original normalization. -/
theorem quadratic_join_raw (positive : 0 < parameter)
    (first : Turning.Reduction primary (quadraticKernel parameter) parameter)
    (second : Turning.Reduction complementary (complementaryQuadraticKernel parameter) parameter) :
    (quadratic_join first second).raw = 4 := by
  have actual := (quadratic_join first second).closed_raw_eq_four_mul (quadratic_reduction_closed first second)
  rewrite [quadratic_join_turn positive first second] at actual
  exact actual

/-- Adopt a supplied original unit-circle preparation in the same original quadratic comparison constructor.

The exact original curve equality transports the dependent constructor; it
retains the supplied original derivative and path owners rather than preparing
a replacement curve.
-/
@[expose] def circle_one_comparison (prepared : Turning.Prepared (circle 1) (-1) 1) :
    Turn.Path.Winding.Comparison prepared.edge (1 : Rational) :=
  let construct : ∀ original : Turning.Prepared (quadratic 1) (-1) 1,
      Turn.Path.Winding.Comparison original.edge (1 : Rational) :=
    fun original => quadratic_comparison (by decide) original
  let actual : ∀ original : Turning.Prepared (circle 1) (-1) 1,
      Turn.Path.Winding.Comparison original.edge (1 : Rational) := quadratic_one ▸ construct
  actual prepared

/-- Adopt the supplied opposite original unit-circle preparation through its exact complementary curve equality. -/
@[expose] def circle_neg_one_comparison (prepared : Turning.Prepared (circle (-1)) (-1) 1) :
    Turn.Path.Winding.Comparison prepared.edge (1 : Rational) :=
  let construct : ∀ original : Turning.Prepared (complementaryQuadratic 1) (-1) 1,
      Turn.Path.Winding.Comparison original.edge (1 : Rational) :=
    fun original => complementaryQuadratic_comparison (by decide) original
  let actual : ∀ original : Turning.Prepared (circle (-1)) (-1) 1,
      Turn.Path.Winding.Comparison original.edge (1 : Rational) := complementaryQuadratic_one ▸ construct
  actual prepared

/-- Any supplied original unit-circle comparison has one independently determined positive-real-cut crossing. -/
theorem circle_one_crossings (prepared : Turning.Prepared (circle 1) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = 1 := by
  let Claim (curve : RationalCurve) : Prop := ∀ original : Turning.Prepared curve (-1) 1,
    ∀ retained : Turn.Path.Winding.Comparison original.edge (1 : Rational), retained.traversal.crossings = 1
  have original : Claim (quadratic 1) := fun prepared comparison => quadratic_crossings (by decide) prepared comparison
  have actual : Claim (circle 1) := quadratic_one ▸ original
  exact actual prepared comparison

/-- Any supplied opposite original unit-circle comparison has no positive-real-cut crossing on its negative-axis cut. -/
theorem circle_neg_one_crossings (prepared : Turning.Prepared (circle (-1)) (-1) 1)
    (comparison : Turn.Path.Winding.Comparison prepared.edge (1 : Rational)) :
    comparison.traversal.crossings = 0 := by
  let Claim (curve : RationalCurve) : Prop := ∀ original : Turning.Prepared curve (-1) 1,
    ∀ retained : Turn.Path.Winding.Comparison original.edge (1 : Rational), retained.traversal.crossings = 0
  have original : Claim (complementaryQuadratic 1) :=
    fun prepared comparison => complementaryQuadratic_crossings (by decide) prepared comparison
  have actual : Claim (circle (-1)) := complementaryQuadratic_one ▸ original
  exact actual prepared comparison

section OriginalUnitCircle

variable {right : Turning.Prepared (circle 1) (-1) 1}
variable {left : Turning.Prepared (circle (-1)) (-1) 1}

/-- The supplied original unit-circle reductions meet at their actual upper-axis endpoint. -/
theorem circle_reduction_meeting (first : Turning.Reduction right kernel (1 : Rational))
    (second : Turning.Reduction left kernel (1 : Rational)) :
    (circle 1).point first.1.interval.upper = (circle (-1)).point second.1.interval.lower := by
  have actual := (quadratic_meetings 1).1
  rewrite [quadratic_one, complementaryQuadratic_one] at actual
  rewrite [first.1.stop_eq, second.1.start_eq, right.edge_eq, left.edge_eq]
  exact actual

/-- The same two supplied original unit-circle reductions close at their actual lower-axis endpoint. -/
theorem circle_reduction_closed (first : Turning.Reduction right kernel (1 : Rational))
    (second : Turning.Reduction left kernel (1 : Rational)) :
    (circle (-1)).point second.1.interval.upper = (circle 1).point first.1.interval.lower := by
  have actual := (quadratic_meetings 1).2
  rewrite [quadratic_one, complementaryQuadratic_one] at actual
  rewrite [second.1.stop_eq, first.1.start_eq, left.edge_eq, right.edge_eq]
  exact actual

/-- Join the actual original unit-circle reductions while retaining their supplied derivative and comparison caches. -/
@[expose] def circle_join (first : Turning.Reduction right kernel (1 : Rational))
    (second : Turning.Reduction left kernel (1 : Rational)) : Turning.Join first second :=
  Turning.Join.ofMeeting first second (circle_reduction_meeting first second)

/-- The original unit-circle geometric covers independently compute one positive full turn. -/
theorem circle_join_turn (first : Turning.Reduction right kernel (1 : Rational))
    (second : Turning.Reduction left kernel (1 : Rational)) :
    (circle_join first second).turn = Turn.Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
  rewrite [(circle_join first second).turn_of_closed (circle_reduction_closed first second)]
  change Turn.Lifted.integerTurns _ (first.1.traversal.crossings + second.1.traversal.crossings) = _
  rewrite [circle_one_crossings right first.1, circle_neg_one_crossings left second.1]
  rfl

/-- The same original joined circle raw reading is four, with its actual axis phases and original normalization. -/
theorem circle_join_raw (first : Turning.Reduction right kernel (1 : Rational))
    (second : Turning.Reduction left kernel (1 : Rational)) : (circle_join first second).raw = 4 := by
  have actual := (circle_join first second).closed_raw_eq_four_mul (circle_reduction_closed first second)
  rewrite [circle_join_turn first second] at actual
  exact actual

end OriginalUnitCircle

/-- The actual primary quadratic point starts at the same original unit point. -/
private theorem quadratic_zero (positive : 0 < parameter) : (quadratic parameter).point 0 = 1 := by
  have real := (quadratic_point_coordinates positive 0).1
  have imaginary := (quadratic_point_coordinates positive 0).2
  have denominator : 1 + parameter * (0 : Rational) ^ 2 = 1 := by ring1
  rewrite [denominator, Rat.Fraction.Field.mul_one_direct] at real imaginary
  apply Gaussian.Basic.ext
  · change ((quadratic parameter).point 0).re = 1
    exact real.trans (by ring1)
  · change ((quadratic parameter).point 0).im = 0
    exact imaginary.trans (by ring1)

/-- The actual quadratic point has nonnegative imaginary coordinate for a nonnegative parameter. -/
private theorem quadratic_imaginary_nonnegative (positive : 0 < parameter) (time : Rational)
    (nonnegative : 0 ≤ time) : 0 ≤ ((quadratic parameter).point time).im := by
  have actual := (quadratic_point_coordinates positive time).2
  have scaled := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) nonnegative
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := 1 + parameter * time ^ 2) _
    (quadratic_denominator_pos positive time)
  rewrite [Rat.Fraction.Field.zero_mul_direct, actual]
  exact scaled

/-- A negative actual quadratic parameter gives a strictly negative original imaginary coordinate. -/
private theorem quadratic_imaginary_negative (positive : 0 < parameter) (time : Rational)
    (negative : time < 0) : ((quadratic parameter).point time).im < 0 := by
  have actual := (quadratic_point_coordinates positive time).2
  have scaled := Arithmetic.mul_neg_of_pos_of_neg_direct (by decide : (0 : Rational) < 2) negative
  apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := 1 + parameter * time ^ 2) _
    (quadratic_denominator_pos positive time)
  rewrite [Rat.Fraction.Field.zero_mul_direct, actual]
  exact scaled

/-- A supplied original circle-parameter path derives its independent geometric signed cut count.

The actual prepared curve and its independently retained comparison share
their original proper physical interval. True domain and point readbacks
identify the parameter as a signed multiple of elapsed time. Coordinate
signs telescope the comparison's original whole-cell cover, including the
initial positive axis and stationary case; neither a raw winding reading
nor a source, endpoint potential or proposed correction is an input.
-/
theorem quadratic_parameter_crossings {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter)
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (quadratic parameter).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = if coefficient < 0 then -1 else 0 := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
    change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
    rewrite [initialTime, terminalTime] at contained
    exact contained
  have imaginary (time : Rational) (lower : start ≤ time) (upper : time ≤ stop) :
      prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq *
        ((quadratic parameter).point (coefficient * (time - start))).im := by
    have actual := congrArg Pair.im (prepared.value_eq parameter time (defined time lower upper))
    change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at actual
    rewrite [points time lower upper] at actual
    exact actual
  by_cases negative : coefficient < 0
  · rewrite [ite_eq_left negative]
    have afterNegative (time : Rational) (after : start < time) (upper : time ≤ stop) :
        prepared.edge.imagPart.eval time < 0 := by
      rewrite [imaginary time after.le upper]
      exact Arithmetic.mul_neg_of_pos_of_neg_direct (prepared.scale_positive time (defined time after.le upper))
        (quadratic_imaginary_negative positive _ (Arithmetic.mul_neg_of_neg_of_pos_direct negative
          (Arithmetic.sub_pos_direct after)))
    have pointInitial : curve.point start = 1 := by
      rewrite [points start (Basic.le_refl _) proper.le, show coefficient * (start - start) = 0 by ring1,
        quadratic_zero positive]
      rfl
    have initialReal : 0 < prepared.edge.realPart.eval start := by
      have actual := congrArg Pair.re (prepared.value_eq parameter start (defined start (Basic.le_refl _) proper.le))
      change prepared.edge.realPart.eval start = (curve.denominatorAt start).normSq * (curve.point start).re at actual
      rewrite [pointInitial] at actual
      change prepared.edge.realPart.eval start = (curve.denominatorAt start).normSq * 1 at actual
      rewrite [Rat.Fraction.Field.mul_one_direct] at actual
      exact actual.symm ▸ prepared.scale_positive start (defined start (Basic.le_refl _) proper.le)
    have initialImaginary : prepared.edge.imagPart.eval start = 0 := by
      have actual := congrArg Pair.im (prepared.value_eq parameter start (defined start (Basic.le_refl _) proper.le))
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
      (quadratic_imaginary_nonnegative positive _ (Arithmetic.mul_nonneg_direct nonnegative
        (Arithmetic.sub_nonneg_direct bounds.1)))

/-- A signed elapsed-time circle path starts on the included ray of its original retained endpoint sample.

The physical point law gives the unit initial point. The original cleared
edge's positive denominator quadrance identifies that same cached sample
direction, without constructing a normalization or replacing its path.
-/
theorem quadratic_parameter_initial_direction {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter)
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (quadratic parameter).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.initial.direction = Turn.Direction.one := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have domain : curve.denominatorAt comparison.interval.lower ≠ 0 := by
    rewrite [initialTime]
    exact defined start (Basic.le_refl _) proper.le
  have point : curve.point comparison.interval.lower = 1 := by
    rewrite [initialTime, points start (Basic.le_refl _) proper.le,
      show coefficient * (start - start) = 0 by ring1, quadratic_zero positive]
    rfl
  apply comparison.traversal.initial.direction_eq_of_scale
    (curve.denominatorAt comparison.interval.lower).normSq (prepared.scale_positive _ domain) Turn.Direction.one
  have actual := prepared.value_eq parameter comparison.interval.lower domain
  change Turn.Path.value prepared.edge parameter comparison.interval.lower =
    Pair.scale (curve.denominatorAt comparison.interval.lower).normSq
      ⟨(curve.point comparison.interval.lower).re, (curve.point comparison.interval.lower).im⟩ at actual
  rewrite [point] at actual
  exact actual

/-- The original signed circle scan has its complete terminal lift and geometrically determined integer correction.

The same actual terminal direction remains cached. Its full signed turn
combines that ray with the original whole-path cover's derived negative,
positive or stationary cut correction; no winding equality is an input.
-/
theorem quadratic_parameter_turn {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter)
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (quadratic parameter).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.turn =
      Turn.Lifted.compose (Turn.Lifted.positiveTurn comparison.traversal.positive
        comparison.traversal.terminal.direction)
        (Turn.Lifted.integerTurns comparison.traversal.positive (if coefficient < 0 then -1 else 0)) := by
  have initial := quadratic_parameter_initial_direction positive prepared proper coefficient defined points comparison
  have crossings := quadratic_parameter_crossings positive prepared proper coefficient defined points comparison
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
theorem quadratic_parameter_winding {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter)
    (prepared : Turning.Prepared curve start stop) (proper : start < stop) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      curve.point time = (quadratic parameter).point (coefficient * (time - start)))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.turn.winding = if coefficient < 0 then -1 else 0 := by
  rewrite [quadratic_parameter_turn positive prepared proper coefficient defined points comparison,
    Turn.Lifted.compose_winding]
  change 0 + (if coefficient < 0 then (-1 : Int) else 0) +
    Turn.Direction.carry comparison.traversal.positive comparison.traversal.terminal.direction Turn.Direction.one = _
  rewrite [Turn.Direction.carry_one_right, Int.zero_add, Int.add_zero]
  rfl

/-- The two original circle points retain their exact cleared oriented determinant. -/
private theorem quadratic_point_cross_cleared (parameterPositive : 0 < parameter) (first last : Rational) :
    (((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational parameter)).re
        * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair Rational
        parameter)).im -
      ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
          parameter)).im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
          Rational parameter)).re) *
      (1 + parameter * first ^ 2) * (1 + parameter * last ^ 2) = 2 * (last - first) * (1 + parameter * first * last)
          := by
  have rearrange (a b c d s t : Rational) :
      (a * d - b * c) * s * t = (a * s) * (d * t) - (b * s) * (c * t) := by ring1
  rewrite [rearrange, (quadratic_point_coordinates parameterPositive first).1, (quadratic_point_coordinates
      parameterPositive first).2,
    (quadratic_point_coordinates parameterPositive last).1, (quadratic_point_coordinates parameterPositive last).2]
  ring1

/-- Strictly increasing same-sign circle parameters retain positive orientation after one genuine constant base. -/
private theorem quadratic_based_point_cross_positive (parameterPositive : 0 < parameter) (base : Pair Rational
    parameter) (nonzero : base ≠ 0)
    (first last : Rational) (ordered : first < last) (sameSign : 0 ≤ first * last) :
    0 < (base * (⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
        parameter)).re * (base * (⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ :
        Pair Rational parameter)).im -
      (base * (⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
          parameter)).im * (base * (⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ :
          Pair Rational parameter)).re := by
  have cleared := quadratic_point_cross_cleared parameterPositive first last
  have rhs := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) (Arithmetic.sub_pos_direct ordered))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
      (Arithmetic.mul_nonneg_direct parameterPositive.le sameSign))
  have denominator (time : Rational) : 0 < 1 + parameter * time ^ 2 :=
    quadratic_denominator_pos parameterPositive time
  have switched : (1 + parameter * last ^ 2) * ((1 + parameter * first ^ 2) *
      (((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
          parameter)).re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
          Rational parameter)).im -
        ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
            parameter)).im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
            Rational parameter)).re)) =
      2 * (last - first) * (1 + parameter * first * last) :=
    (show (1 + parameter * last ^ 2) * ((1 + parameter * first ^ 2) *
        (((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
            parameter)).re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
            Rational parameter)).im -
          ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
              parameter)).im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
              Rational parameter)).re)) =
      (((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
          parameter)).re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
          Rational parameter)).im -
        ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
            parameter)).im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
            Rational parameter)).re) *
        (1 + parameter * first ^ 2) * (1 + parameter * last ^ 2) by ring1).trans cleared
  have oriented : 0 < ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair
      Rational parameter)).re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ :
      Pair Rational parameter)).im -
      ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
          parameter)).im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair
          Rational parameter)).re :=
    Arithmetic.pos_of_mul_pos_right_direct
      (Arithmetic.pos_of_mul_pos_right_direct
        (rhs.trans_eq ((show 2 * (last - first) * (1 + parameter * (first * last)) =
          2 * (last - first) * (1 + parameter * first * last) by ring1).trans switched.symm))
        (denominator last).le)
      (denominator first).le
  have norm := Pair.norm_pos parameterPositive base nonzero
  have identity (r i a b c d : Rational) :
      (r * a - parameter * i * b) * (r * d + i * c) -
        (r * b + i * a) * (r * c - parameter * i * d) =
      (r * r + parameter * i * i) * (a * d - b * c) := by ring1
  change 0 < (base.re * ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair
      Rational parameter)).re -
      parameter * base.im * ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair
          Rational parameter)).im) *
      (base.re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair Rational
          parameter)).im + base.im * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩
          : Pair Rational parameter)).re) -
    (base.re * ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩ : Pair Rational
        parameter)).im + base.im * ((⟨((quadratic parameter).point first).re, ((quadratic parameter).point first).im⟩
        : Pair Rational parameter)).re) *
      (base.re * ((⟨((quadratic parameter).point last).re, ((quadratic parameter).point last).im⟩ : Pair Rational
          parameter)).re - parameter * base.im * ((⟨((quadratic parameter).point last).re, ((quadratic
          parameter).point last).im⟩ : Pair Rational parameter)).im)
  rewrite [identity]
  exact Arithmetic.mul_pos_direct norm oriented

/-- The same original sample lengths transport a based circle determinant to its retained cleared-edge rays. -/
private theorem quadratic_based_sample_cross_positive {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (base : Pair Rational
        parameter) (baseNonzero : base ≠ 0)
    (coordinate : Rational → Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop → prepared.position parameter time = base * (⟨((quadratic
        parameter).point (coordinate time)).re, ((quadratic parameter).point (coordinate time)).im⟩ : Pair Rational
        parameter))
    {firstTime lastTime : Rational} (first : Turn.Path.Sample prepared.edge parameter firstTime)
    (last : Turn.Path.Sample prepared.edge parameter lastTime)
    (firstLower : start ≤ firstTime) (firstUpper : firstTime ≤ stop)
    (lastLower : start ≤ lastTime) (lastUpper : lastTime ≤ stop)
    (ordered : coordinate firstTime < coordinate lastTime)
    (sameSign : 0 ≤ coordinate firstTime * coordinate lastTime) :
    0 < Turn.Direction.cross first.direction last.direction := by
  have firstValue := prepared.value_eq parameter firstTime (defined firstTime firstLower firstUpper)
  have lastValue := prepared.value_eq parameter lastTime (defined lastTime lastLower lastUpper)
  have determinant :
      (Turn.Path.value prepared.edge parameter firstTime).re * (Turn.Path.value prepared.edge parameter lastTime).im -
        (Turn.Path.value prepared.edge parameter firstTime).im * (Turn.Path.value prepared.edge parameter lastTime).re =
      ((curve.denominatorAt firstTime).normSq * (curve.denominatorAt lastTime).normSq) *
        ((base * (⟨((quadratic parameter).point (coordinate firstTime)).re, ((quadratic parameter).point (coordinate
            firstTime)).im⟩ : Pair Rational parameter)).re *
          (base * (⟨((quadratic parameter).point (coordinate lastTime)).re, ((quadratic parameter).point (coordinate
              lastTime)).im⟩ : Pair Rational parameter)).im -
          (base * (⟨((quadratic parameter).point (coordinate firstTime)).re, ((quadratic parameter).point (coordinate
              firstTime)).im⟩ : Pair Rational parameter)).im *
            (base * (⟨((quadratic parameter).point (coordinate lastTime)).re, ((quadratic parameter).point (coordinate
                lastTime)).im⟩ : Pair Rational parameter)).re) := by
    rewrite [firstValue, lastValue]
    change ((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).re) *
        ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).im) -
      ((curve.denominatorAt firstTime).normSq * (prepared.position parameter firstTime).im) *
        ((curve.denominatorAt lastTime).normSq * (prepared.position parameter lastTime).re) = _
    rewrite [points firstTime firstLower firstUpper, points lastTime lastLower lastUpper]
    ring1
  have positive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (prepared.scale_positive firstTime (defined firstTime firstLower firstUpper))
      (prepared.scale_positive lastTime (defined lastTime lastLower lastUpper)))
    (quadratic_based_point_cross_positive parameterPositive base baseNonzero _ _ ordered sameSign)
  exact Arithmetic.pos_of_mul_pos_right_direct
    ((positive.trans_eq determinant.symm).trans_eq (first.cross_source_eq last))
    (Arithmetic.mul_pos_direct first.positive last.positive).le
/-- Elapsed parameters on one signed circle path have nonnegative product for every coefficient sign. -/
private theorem quadratic_elapsed_product_nonnegative (coefficient start first last : Rational)
    (firstLower : start ≤ first) (lastLower : start ≤ last) :
    0 ≤ (coefficient * (first - start)) * (coefficient * (last - start)) := by
  have positive := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct coefficient)
    (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct firstLower) (Arithmetic.sub_nonneg_direct lastLower))
  have identity : coefficient ^ 2 * ((first - start) * (last - start)) =
      (coefficient * (first - start)) * (coefficient * (last - start)) := by ring1
  exact positive.trans_eq identity

/-- A negative original circle coefficient strictly reverses its genuine elapsed parameters. -/
private theorem quadratic_elapsed_decreasing (coefficient start first last : Rational)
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
private theorem quadratic_based_parameter_sector {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (base : Pair Rational
        parameter) (nonzero : base ≠ 0)
    (coefficient : Rational) (positive : 0 < coefficient)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      prepared.position parameter time = base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
          ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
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
  have step := quadratic_based_sample_cross_positive parameterPositive prepared base nonzero (fun time => coefficient
      * (time - start))
    defined points first last firstBounds.1 firstBounds.2 lastBounds.1 lastBounds.2
    (increasing firstTime lastTime ordered)
    (quadratic_elapsed_product_nonnegative coefficient start _ _ firstBounds.1 lastBounds.1)
  refine ⟨step, ?_⟩
  by_cases initial : firstTime = comparison.interval.lower
  · exact .inl (Turn.Path.Sample.direction_eq_of_source_eq first comparison.traversal.initial
      (congrArg (Turn.Path.value prepared.edge parameter) initial))
  · have after := lt_of_le_of_ne firstInside.1 (Ne.symm initial)
    have baseInside : comparison.interval.Contains comparison.interval.lower :=
      ⟨Basic.le_refl _, comparison.interval.valid⟩
    have baseBounds := inside comparison.interval.lower baseInside
    exact .inr (.inl ⟨quadratic_based_sample_cross_positive parameterPositive prepared base nonzero
      (fun time => coefficient * (time - start)) defined points comparison.traversal.initial first
      baseBounds.1 baseBounds.2 firstBounds.1 firstBounds.2
      (increasing _ _ after) (quadratic_elapsed_product_nonnegative coefficient start _ _ baseBounds.1 firstBounds.1),
          step⟩)

/-- A genuinely based negative circle parameter gives a reverse sector of the same original compared path.

Every retained sample pair is oppositely ordered by the actual coefficient.
The terminal sample is the sector base, so the included-cut contribution
is derived from the original whole cover rather than a selected endpoint.
-/
private theorem quadratic_based_parameter_reverse_sector {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (base : Pair Rational
        parameter) (nonzero : base ≠ 0)
    (coefficient : Rational) (negative : coefficient < 0)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      prepared.position parameter time = base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
          ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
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
  have step := quadratic_based_sample_cross_positive parameterPositive prepared base nonzero (fun time => coefficient
      * (time - start))
    defined points last first lastBounds.1 lastBounds.2 firstBounds.1 firstBounds.2
    (quadratic_elapsed_decreasing coefficient start _ _ negative ordered)
    (quadratic_elapsed_product_nonnegative coefficient start _ _ lastBounds.1 firstBounds.1)
  refine ⟨step, ?_⟩
  by_cases terminal : lastTime = comparison.interval.upper
  · exact .inl (Turn.Path.Sample.direction_eq_of_source_eq last comparison.traversal.terminal
      (congrArg (Turn.Path.value prepared.edge parameter) terminal))
  · have before := lt_of_le_of_ne lastInside.2 terminal
    have baseInside : comparison.interval.Contains comparison.interval.upper :=
      ⟨comparison.interval.valid, Basic.le_refl _⟩
    have baseBounds := inside comparison.interval.upper baseInside
    exact .inr (.inl ⟨quadratic_based_sample_cross_positive parameterPositive prepared base nonzero
      (fun time => coefficient * (time - start)) defined points comparison.traversal.terminal last
      baseBounds.1 baseBounds.2 lastBounds.1 lastBounds.2
      (quadratic_elapsed_decreasing coefficient start _ _ negative before)
      (quadratic_elapsed_product_nonnegative coefficient start _ _ baseBounds.1 lastBounds.1), step⟩)
/-- The original forward cover contributes exactly the carry between its retained based-circle endpoint samples. -/
private theorem quadratic_based_parameter_crossings_positive {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Pair Rational parameter) (nonzero : base ≠ 0) (coefficient : Rational) (positive : 0 < coefficient)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      prepared.position parameter time = base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
          ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have intervalProper : comparison.interval.lower < comparison.interval.upper := by
    rewrite [initialTime, terminalTime]
    exact proper
  have count := comparison.traversal.cover.crossings_sector comparison.traversal.initial
    comparison.traversal.terminal comparison.traversal.initial.direction intervalProper
    (quadratic_based_parameter_sector parameterPositive prepared base nonzero coefficient positive defined points
        comparison)
  rewrite [Turn.Direction.branchCarry_of_not_before _ _
    (Turn.Direction.before_irrefl comparison.traversal.initial.direction)] at count
  exact comparison.traversal.crossings_eq.trans (count.trans (by omega0))

/-- The original reverse cover contributes the true based endpoint carry minus the included positive-cut unit. -/
private theorem quadratic_based_parameter_crossings_negative {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Pair Rational parameter) (nonzero : base ≠ 0) (coefficient : Rational) (negative : coefficient < 0)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      prepared.position parameter time = base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
          ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction - 1 := by
  have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have intervalProper : comparison.interval.lower < comparison.interval.upper := by
    rewrite [initialTime, terminalTime]
    exact proper
  have sector : Turn.Path.ReverseSectorSteps prepared.edge comparison.interval
      comparison.traversal.terminal.direction :=
    quadratic_based_parameter_reverse_sector parameterPositive prepared base nonzero coefficient negative defined
        points comparison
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
public theorem quadratic_parameter_crossings_mul {curve : RationalCurve} {start stop : Rational}
    (parameterPositive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Pair Rational parameter) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (points : ∀ time, start ≤ time → time ≤ stop →
      prepared.position parameter time = base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
          ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter) :
    comparison.traversal.crossings = Turn.Direction.branchCarry
      comparison.traversal.initial.direction comparison.traversal.terminal.direction +
      (if coefficient < 0 then (-1 : Int) else 0) := by
  rcases lt_trichotomy coefficient 0 with negative | zero | positive
  · have original := quadratic_based_parameter_crossings_negative parameterPositive prepared proper base nonzero
      coefficient negative
      defined points comparison
    rewrite [ite_eq_left negative]
    omega0
  · have initialTime : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
    have terminalTime : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
    have inside (time : Rational) (contained : comparison.interval.Contains time) : start ≤ time ∧ time ≤ stop := by
      change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper at contained
      rewrite [initialTime, terminalTime] at contained
      exact contained
    have constant (time : Rational) (lower : start ≤ time) (upper : time ≤ stop) : prepared.position parameter time =
        base := by
      have actual := points time lower upper
      rewrite [zero, Rat.Fraction.zero_mul, quadratic_zero parameterPositive] at actual
      change prepared.position parameter time = base * 1 at actual
      exact actual.trans (by
        apply Pair.ext
        · change base.re * 1 - parameter * base.im * 0 = base.re
          ring1
        · change base.re * 0 + base.im * 1 = base.im
          ring1)
    have scalePositive (time : Rational) (contained : comparison.interval.Contains time) :
        0 < (curve.denominatorAt time).normSq :=
      prepared.scale_positive time (defined time (inside time contained).1 (inside time contained).2)
    have values (time : Rational) (contained : comparison.interval.Contains time) :
        Turn.Path.value prepared.edge parameter time = Pair.scale (curve.denominatorAt time).normSq
          base := by
      have bounds := inside time contained
      have actual := prepared.value_eq parameter time (defined time bounds.1 bounds.2)
      change Turn.Path.value prepared.edge parameter time = Pair.scale (curve.denominatorAt time).normSq
        (prepared.position parameter time) at actual
      rewrite [constant time bounds.1 bounds.2] at actual
      exact actual
    have count := comparison.crossings_of_positive_ray base
      (fun time => (curve.denominatorAt time).normSq) scalePositive values
    have turn := comparison.turn_of_positive_ray base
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
  · have original := quadratic_based_parameter_crossings_positive parameterPositive prepared proper base nonzero
      coefficient positive
      defined points comparison
    rewrite [ite_eq_right positive.not_gt]
    omega0

/-- The same based quadratic endpoint samples multiply by the actual original relative endpoint ray.

All positions use the retained quadratic pair multiplication. The supplied
normalizations read the original curve endpoints; no new sample, curve,
product factory or scanner is constructed.
-/
theorem quadratic_parameter_product_mul {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Pair Rational parameter) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (positions : ∀ time, start ≤ time → time ≤ stop → prepared.position parameter time =
      base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
        ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
    (relative : Turn.Direction parameter)
    (relativeOriginal : relative.value = Turn.Direction.normalizedPair
      (⟨((quadratic parameter).point (coefficient * (stop - start))).re,
        ((quadratic parameter).point (coefficient * (stop - start))).im⟩ : Pair Rational parameter)) :
    Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction relative =
      comparison.traversal.terminal.direction := by
  let last : Pair Rational parameter :=
    ⟨((quadratic parameter).point (coefficient * (stop - start))).re,
      ((quadratic parameter).point (coefficient * (stop - start))).im⟩
  have lastNonzero : last ≠ 0 := quadratic_point_nonzero positive _
  have startEq : comparison.interval.lower = start := comparison.start_eq.trans prepared.edge_start
  have stopEq : comparison.interval.upper = stop := comparison.stop_eq.trans prepared.edge_stop
  have initial : prepared.position parameter comparison.interval.lower = base := by
    have original := positions start (Basic.le_refl _) proper.le
    rewrite [show coefficient * (start - start) = 0 by ring1, quadratic_zero positive] at original
    change prepared.position parameter start = base * 1 at original
    apply (congrArg (prepared.position parameter) startEq).trans
    apply original.trans
    apply Pair.ext
    · change base.re * 1 - parameter * base.im * 0 = base.re
      ring1
    · change base.re * 0 + base.im * 1 = base.im
      ring1
  have terminal : prepared.position parameter comparison.interval.upper = base * last :=
    (congrArg (prepared.position parameter) stopEq).trans (positions stop proper.le (Basic.le_refl _))
  have initialDomain : curve.denominatorAt comparison.interval.lower ≠ 0 := by
    rewrite [startEq]
    exact defined start (Basic.le_refl _) proper.le
  have terminalDomain : curve.denominatorAt comparison.interval.upper ≠ 0 := by
    rewrite [stopEq]
    exact defined stop proper.le (Basic.le_refl _)
  have firstReading := (congrArg Turn.Direction.value comparison.traversal.initial.direction_eq).symm.trans
    (prepared.normalized_sample parameter _ comparison.traversal.initial initialDomain)
  change comparison.traversal.initial.direction.value =
    Turn.Direction.normalizedPair (prepared.position parameter comparison.interval.lower) at firstReading
  have firstDirection : comparison.traversal.initial.direction = Turn.Direction.ofPair base nonzero :=
    Turn.Direction.ext (firstReading.trans (congrArg Turn.Direction.normalizedPair initial))
  have relativeDirection : relative = Turn.Direction.ofPair last lastNonzero := Turn.Direction.ext relativeOriginal
  have productNonzero := Pair.mul_ne_zero_of_pos_parameter positive _ _ nonzero lastNonzero
  have lastReading := (congrArg Turn.Direction.value comparison.traversal.terminal.direction_eq).symm.trans
    (prepared.normalized_sample parameter _ comparison.traversal.terminal terminalDomain)
  change comparison.traversal.terminal.direction.value =
    Turn.Direction.normalizedPair (prepared.position parameter comparison.interval.upper) at lastReading
  have lastDirection : Turn.Direction.ofPair (base * last) productNonzero =
      comparison.traversal.terminal.direction :=
    (Turn.Direction.ext (lastReading.trans (congrArg Turn.Direction.normalizedPair terminal))).symm
  exact (congrArg₂ (Turn.Direction.multiply comparison.traversal.positive) firstDirection relativeDirection).trans
    ((Turn.Direction.ofPair_mul comparison.traversal.positive base last nonzero lastNonzero).trans lastDirection)

/-- Genuine based quadratic geometry gives the supplied comparison's full relative lifted turn and signed cut.

The actual relative endpoint readback determines its product with both
original endpoint phases. The same cover derives the independent cut
integer, including the negative and stationary branches; the endpoint
product by itself is not used to infer winding.
-/
theorem quadratic_parameter_turn_mul {curve : RationalCurve} {start stop : Rational}
    (positive : 0 < parameter) (prepared : Turning.Prepared curve start stop) (proper : start < stop)
    (base : Pair Rational parameter) (nonzero : base ≠ 0) (coefficient : Rational)
    (defined : ∀ time, start ≤ time → time ≤ stop → curve.denominatorAt time ≠ 0)
    (positions : ∀ time, start ≤ time → time ≤ stop → prepared.position parameter time =
      base * (⟨((quadratic parameter).point (coefficient * (time - start))).re,
        ((quadratic parameter).point (coefficient * (time - start))).im⟩ : Pair Rational parameter))
    (comparison : Turn.Path.Winding.Comparison prepared.edge parameter)
    (relative : Turn.Direction parameter)
    (relativeOriginal : relative.value = Turn.Direction.normalizedPair
      (⟨((quadratic parameter).point (coefficient * (stop - start))).re,
        ((quadratic parameter).point (coefficient * (stop - start))).im⟩ : Pair Rational parameter)) :
    comparison.traversal.turn = Turn.Lifted.compose
      (Turn.Lifted.positiveTurn comparison.traversal.positive relative)
      (Turn.Lifted.integerTurns comparison.traversal.positive (if coefficient < 0 then -1 else 0)) := by
  have product := quadratic_parameter_product_mul positive prepared proper base nonzero coefficient defined
    positions comparison relative relativeOriginal
  have count := quadratic_parameter_crossings_mul positive prepared proper base nonzero coefficient defined
    positions comparison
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

end Purelib.RationalFunctions.Curve.Canonical.Circle
