module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Tactic.QuotientFreeOmega

/-!
# Positive rescaling of two original paths

The actual original polynomial pairs may differ by a nonconstant positive
factor. Both independently supplied comparisons retain their own strict
whole-cell covers, cut trees and endpoint normalization caches. Geometric
sign agreement identifies their crossings before either raw index is read.
-/

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Sample

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Positive scaling of two original sample values identifies their same retained normalized directions.

Both samples and their original normalization factors remain supplied
inputs. Equality follows from the actual positive ray relation, including
all axis directions, without constructing another sample.
-/
public theorem direction_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    {parameter firstTime secondTime : Rational} (first : Sample firstEdge parameter firstTime)
    (second : Sample secondEdge parameter secondTime) (factor : Rational) (positive : 0 < factor)
    (scaled : value secondEdge parameter secondTime = Pair.scale factor (value firstEdge parameter firstTime)) :
    second.direction = first.direction :=
  second.direction_eq.symm.trans
    (((Direction.ofPair_eq_iff (value firstEdge parameter firstTime) (value secondEdge parameter secondTime)
      first.nonzero second.nonzero).mpr ⟨factor, positive, scaled⟩).symm.trans first.direction_eq)

/-- Negative rescaling identifies the opposite of the SAME original retained normalized sample ray.

Both supplied sample records and their true original normalization lengths
remain unchanged. The original negative-scalar normalization theorem
derives the projected ray action without supplying any path winding.
-/
public theorem direction_eq_of_negative_scale {firstEdge secondEdge : PolynomialEdge}
    {parameter firstTime secondTime : Rational} (first : Sample firstEdge parameter firstTime)
    (second : Sample secondEdge parameter secondTime) (factor : Rational) (negative : factor < 0)
    (scaled : value secondEdge parameter secondTime = Pair.scale factor (value firstEdge parameter firstTime)) :
    second.direction = first.direction.opposite :=
  second.direction_eq.symm.trans
    ((Direction.ext (congrArg Direction.normalizedPair scaled)).trans
      ((Direction.ofPair_scale_of_neg factor negative _ first.nonzero).trans
        (congrArg Direction.opposite first.direction_eq)))

/-- Two original collinear sample values with a true positive coordinate product retain the same normalized ray.

The original positive normalization lengths relate the scalar determinant
and selected product to both retained directions. The positive product
excludes the opposite-ray case without constructing another normalization.
-/
public theorem direction_eq_of_collinear_product {firstEdge secondEdge : PolynomialEdge}
    {parameter firstTime secondTime : Rational} (first : Sample firstEdge parameter firstTime)
    (second : Sample secondEdge parameter secondTime) (imaginary : Bool)
    (collinear : (value firstEdge parameter firstTime).re * (value secondEdge parameter secondTime).im -
      (value firstEdge parameter firstTime).im * (value secondEdge parameter secondTime).re = 0)
    (product : 0 < (if imaginary then (value firstEdge parameter firstTime).im
        else (value firstEdge parameter firstTime).re) *
      (if imaginary then (value secondEdge parameter secondTime).im
        else (value secondEdge parameter secondTime).re)) : second.direction = first.direction := by
  have lengths := Arithmetic.mul_pos_direct first.positive second.positive
  have scaledCross : (first.length * second.length) * Direction.cross first.direction second.direction = 0 := by
    have actual := collinear
    rewrite [first.source_eq, second.source_eq] at actual
    change (first.length * first.direction.value.re) * (second.length * second.direction.value.im) -
      (first.length * first.direction.value.im) * (second.length * second.direction.value.re) = 0 at actual
    exact (show (first.length * second.length) * Direction.cross first.direction second.direction =
      (first.length * first.direction.value.re) * (second.length * second.direction.value.im) -
        (first.length * first.direction.value.im) * (second.length * second.direction.value.re) by
      dsimp only [Direction.cross]; ring1).trans actual
  have crossZero : Direction.cross first.direction second.direction = 0 :=
    Fraction.mul_left_cancel_of_nonzero lengths.ne'
      (scaledCross.trans (Fraction.Field.mul_zero_direct _).symm)
  have selected : 0 < (if imaginary then first.direction.value.im else first.direction.value.re) *
      (if imaginary then second.direction.value.im else second.direction.value.re) := by
    have actual := product
    rewrite [first.source_eq, second.source_eq] at actual
    have scaled : 0 < (first.length * second.length) *
        ((if imaginary then first.direction.value.im else first.direction.value.re) *
          (if imaginary then second.direction.value.im else second.direction.value.re)) := by
      cases imaginary with
      | false =>
          change 0 < (first.length * first.direction.value.re) *
            (second.length * second.direction.value.re) at actual
          change 0 < (first.length * second.length) * (first.direction.value.re * second.direction.value.re)
          exact actual.trans_eq (by ring1)
      | true =>
          change 0 < (first.length * first.direction.value.im) *
            (second.length * second.direction.value.im) at actual
          change 0 < (first.length * second.length) * (first.direction.value.im * second.direction.value.im)
          exact actual.trans_eq (by ring1)
    exact Arithmetic.pos_of_mul_pos_right_direct scaled lengths.le
  rcases (Direction.cross_zero_iff first.direction second.direction).mp crossZero with same | opposite
  · exact same.symm
  · rewrite [opposite] at selected
    have nonpositive : (if imaginary then second.direction.opposite.value.im else second.direction.opposite.value.re) *
        (if imaginary then second.direction.value.im else second.direction.value.re) ≤ 0 := by
      cases imaginary with
      | false =>
          change -second.direction.value.re * second.direction.value.re ≤ (0 : Rational)
          exact (show -second.direction.value.re * second.direction.value.re =
            0 - second.direction.value.re ^ 2 by ring1).trans_le
              (Boundary.sub_nonpositive_iff.mpr
                (Arithmetic.sq_nonneg_direct second.direction.value.re))
      | true =>
          change -second.direction.value.im * second.direction.value.im ≤ (0 : Rational)
          exact (show -second.direction.value.im * second.direction.value.im =
            0 - second.direction.value.im ^ 2 by ring1).trans_le
              (Boundary.sub_nonpositive_iff.mpr
                (Arithmetic.sq_nonneg_direct second.direction.value.im))
    exact False.elim (selected.not_ge nonpositive)

/-- Original sample rays transport through the supplied parameter map and true positive physical scale. -/
private theorem direction_transport_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    {source target firstTime secondTime : Rational} (change : Pair.ParameterMap Rational source target)
    (first : Sample firstEdge source firstTime) (second : Sample secondEdge target secondTime)
    (factor : Rational) (positive : 0 < factor)
    (scaled : value secondEdge target secondTime =
      Pair.scale factor (change.apply (value firstEdge source firstTime))) :
    second.direction = Direction.transport change first.direction := by
  have originalSource := congrArg Direction.value second.direction_eq
  have scale := congrArg Direction.value
    (Direction.ofPair_scale factor positive (change.apply (value firstEdge source firstTime))
      (change.apply_nonzero _ first.nonzero))
  have mapped := congrArg Direction.value
    (Direction.transport_ofPair change (value firstEdge source firstTime) first.nonzero)
  exact Direction.ext (originalSource.symm.trans ((congrArg Direction.normalizedPair scaled).trans
    (scale.trans (mapped.symm.trans
      (congrArg (fun direction => (Direction.transport change direction).value) first.direction_eq)))))

end Purelib.Geometry.Rational.Plane.Turn.Path.Sample

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data (Sign)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)

/-- Positive pointwise scaling preserves both original coordinate signs throughout the retained interval. -/
public theorem coordinateSigns_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (_second : Comparison secondEdge parameter)
    (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time))
    (time : Rational) (inside : first.interval.Contains time) :
    Sign.ofCoordinate (secondEdge.realPart.eval time) = Sign.ofCoordinate (firstEdge.realPart.eval time) ∧
      Sign.ofCoordinate (secondEdge.imagPart.eval time) = Sign.ofCoordinate (firstEdge.imagPart.eval time) := by
  have real := congrArg Pair.re (scaled time inside)
  have imaginary := congrArg Pair.im (scaled time inside)
  change secondEdge.realPart.eval time = factor time * firstEdge.realPart.eval time at real
  change secondEdge.imagPart.eval time = factor time * firstEdge.imagPart.eval time at imaginary
  exact ⟨(congrArg Sign.ofCoordinate real).trans (ofCoordinate_mul_pos_left _ _ (positive time inside)),
    (congrArg Sign.ofCoordinate imaginary).trans (ofCoordinate_mul_pos_left _ _ (positive time inside))⟩

/-- The two actual cached endpoint directions agree under a positive scaling on their same original interval. -/
public theorem directions_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    second.traversal.initial.direction = first.traversal.initial.direction ∧
      second.traversal.terminal.direction = first.traversal.terminal.direction := by
  have lower := congrArg (fun interval => interval.lower) interval_eq
  have upper := congrArg (fun interval => interval.upper) interval_eq
  constructor
  · exact Sample.direction_eq_of_positive_scale first.traversal.initial second.traversal.initial _
      (positive _ ⟨Basic.le_refl _, first.interval.valid⟩)
      ((congrArg (value secondEdge parameter) lower.symm).trans
        (scaled _ ⟨Basic.le_refl _, first.interval.valid⟩))
  · exact Sample.direction_eq_of_positive_scale first.traversal.terminal second.traversal.terminal _
      (positive _ ⟨first.interval.valid, Basic.le_refl _⟩)
      ((congrArg (value secondEdge parameter) upper.symm).trans
        (scaled _ ⟨first.interval.valid, Basic.le_refl _⟩))

/-- The SAME two supplied endpoint normalization banks retain opposite rays under true negative pointwise scaling.

The original parameter interval and actual endpoint samples are preserved.
This identifies projected directions only; full path windings require
the separate retained-cover geometric argument.
-/
public theorem directions_eq_of_negative_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (negative : ∀ time, first.interval.Contains time → factor time < 0)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    second.traversal.initial.direction = first.traversal.initial.direction.opposite ∧
      second.traversal.terminal.direction = first.traversal.terminal.direction.opposite := by
  have lower := congrArg (fun interval => interval.lower) interval_eq
  have upper := congrArg (fun interval => interval.upper) interval_eq
  constructor
  · exact Sample.direction_eq_of_negative_scale first.traversal.initial second.traversal.initial _
      (negative _ ⟨Basic.le_refl _, first.interval.valid⟩)
      ((congrArg (value secondEdge parameter) lower.symm).trans
        (scaled _ ⟨Basic.le_refl _, first.interval.valid⟩))
  · exact Sample.direction_eq_of_negative_scale first.traversal.terminal second.traversal.terminal _
      (negative _ ⟨first.interval.valid, Basic.le_refl _⟩)
      ((congrArg (value secondEdge parameter) upper.symm).trans
        (scaled _ ⟨first.interval.valid, Basic.le_refl _⟩))

/-- Independent original scans have equal geometric crossings under positive pointwise scaling.

Both actual covers are consumed unchanged. Their different retained cuts
are compared geometrically through whole-cell sign consequences; neither
a raw-index equality nor the desired winding is an assumption.
-/
public theorem crossings_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    second.traversal.crossings = first.traversal.crossings := by
  have reading := Cover.crossings_eq_of_signs first.traversal.cover second.traversal.cover interval_eq
    (fun time inside => by
      have same := first.coordinateSigns_eq_of_positive_scale second factor positive scaled time inside
      exact ⟨same.1.symm, same.2.symm⟩)
  exact second.traversal.crossings_eq.trans (reading.symm.trans first.traversal.crossings_eq.symm)

/-- Positive rescaling retains both actual original positive-cut endpoint phases, including axes. -/
public theorem quarterPhases_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    quarterPhase secondEdge secondEdge.start = quarterPhase firstEdge firstEdge.start ∧
      quarterPhase secondEdge secondEdge.stop = quarterPhase firstEdge firstEdge.stop := by
  have directions := first.directions_eq_of_positive_scale second interval_eq factor positive scaled
  have initial := second.traversal.initial.quarterPhase_eq_of_direction_eq first.traversal.initial directions.1
  have terminal := second.traversal.terminal.quarterPhase_eq_of_direction_eq first.traversal.terminal directions.2
  rewrite [first.start_eq, second.start_eq] at initial
  rewrite [first.stop_eq, second.stop_eq] at terminal
  exact ⟨initial, terminal⟩

/-- Both original open raw Cauchy readings agree with their same factor-four normalization under positive scaling. -/
public theorem raw_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    secondEdge.doubledWinding = firstEdge.doubledWinding := by
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  have crossings := first.crossings_eq_of_positive_scale second interval_eq factor positive scaled
  have phases := first.quarterPhases_eq_of_positive_scale second interval_eq factor positive scaled
  omega0

/-- The two supplied original signed lifted traversals agree under positive pointwise scaling.

The same actual endpoint caches have equal directions, and the independent
whole-cover geometric crossing theorem supplies equal signed counts. The
proof therefore retains every winding and cut contribution, even when the
original scans use different partitions.
-/
public theorem turn_eq_of_positive_scale {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge parameter time = Pair.scale (factor time) (value firstEdge parameter time)) :
    second.traversal.turn = first.traversal.turn := by
  have directions := first.directions_eq_of_positive_scale second interval_eq factor positive scaled
  have crossings := first.crossings_eq_of_positive_scale second interval_eq factor positive scaled
  apply Lifted.compose_left_cancel (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction)
  have reading := second.traversal.initial_compose_turn
  rewrite [directions.1, directions.2, crossings] at reading
  exact reading.trans first.traversal.initial_compose_turn.symm

/-- Original scan banks retain endpoint, cut, raw and lifted readings under genuine positive parameter transport.

The supplied positive map acts on the actual whole-time physical values,
up to a genuine positive scalar. Both original comparisons keep their own
paths, intervals, covers, zero exclusion, cuts and normalization samples.
Finite cover sign transport derives their crossing equality; the actual
endpoint rays and carry-preserving parameter map then determine the full
lifted turn. No scanner, sample, proposed count or turn balance is supplied
or constructed.
-/
public theorem readings_of_parameter_map {firstEdge secondEdge : PolynomialEdge} {source target : Rational}
    (first : Comparison firstEdge source) (second : Comparison secondEdge target)
    (change : Pair.ParameterMap Rational source target) (changePositive : 0 < change.factor)
    (interval_eq : first.interval = second.interval) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (scaled : ∀ time, first.interval.Contains time →
      value secondEdge target time = Pair.scale (factor time) (change.apply (value firstEdge source time))) :
    second.traversal.initial.direction = Direction.transport change first.traversal.initial.direction ∧
      second.traversal.terminal.direction = Direction.transport change first.traversal.terminal.direction ∧
        second.traversal.crossings = first.traversal.crossings ∧
          quarterPhase secondEdge secondEdge.start = quarterPhase firstEdge firstEdge.start ∧
            quarterPhase secondEdge secondEdge.stop = quarterPhase firstEdge firstEdge.stop ∧
              secondEdge.doubledWinding = firstEdge.doubledWinding ∧
                second.traversal.turn = Lifted.transport change changePositive second.traversal.positive
                  first.traversal.turn := by
  have signs (time : Rational) (inside : first.interval.Contains time) :
      Sign.ofCoordinate (secondEdge.realPart.eval time) = Sign.ofCoordinate (firstEdge.realPart.eval time) ∧
        Sign.ofCoordinate (secondEdge.imagPart.eval time) = Sign.ofCoordinate (firstEdge.imagPart.eval time) := by
    have real := congrArg Pair.re (scaled time inside)
    have imaginary := congrArg Pair.im (scaled time inside)
    change secondEdge.realPart.eval time = factor time * firstEdge.realPart.eval time at real
    change secondEdge.imagPart.eval time = factor time * (change.factor * firstEdge.imagPart.eval time) at imaginary
    exact ⟨(congrArg Sign.ofCoordinate real).trans (ofCoordinate_mul_pos_left _ _ (positive time inside)),
      (congrArg Sign.ofCoordinate imaginary).trans
        ((ofCoordinate_mul_pos_left _ _ (positive time inside)).trans
          (ofCoordinate_mul_pos_left _ _ changePositive))⟩
  have crossing := Cover.crossings_eq_of_signs first.traversal.cover second.traversal.cover interval_eq
    (fun time inside => ⟨(signs time inside).1.symm, (signs time inside).2.symm⟩)
  have crossings : second.traversal.crossings = first.traversal.crossings :=
    second.traversal.crossings_eq.trans (crossing.symm.trans first.traversal.crossings_eq.symm)
  have lower := congrArg (fun interval => interval.lower) interval_eq
  have upper := congrArg (fun interval => interval.upper) interval_eq
  have initial := Sample.direction_transport_of_positive_scale change
    first.traversal.initial second.traversal.initial
    _ (positive _ ⟨Basic.le_refl _, first.interval.valid⟩)
    ((congrArg (value secondEdge target) lower.symm).trans
      (scaled _ ⟨Basic.le_refl _, first.interval.valid⟩))
  have terminal := Sample.direction_transport_of_positive_scale change
    first.traversal.terminal second.traversal.terminal
    _ (positive _ ⟨first.interval.valid, Basic.le_refl _⟩)
    ((congrArg (value secondEdge target) upper.symm).trans
      (scaled _ ⟨first.interval.valid, Basic.le_refl _⟩))
  have phases (time : Rational) (inside : first.interval.Contains time) :
      quarterPhase secondEdge time = quarterPhase firstEdge time :=
    congrArg₂ Purelib.Data.Sign.Pair.Cut.quarterPhase (signs time inside).1 (signs time inside).2
  have initialPhase : quarterPhase secondEdge secondEdge.start = quarterPhase firstEdge firstEdge.start :=
    (congrArg (quarterPhase secondEdge) (second.start_eq.symm.trans lower.symm)).trans
      ((phases _ ⟨Basic.le_refl _, first.interval.valid⟩).trans
        (congrArg (quarterPhase firstEdge) first.start_eq))
  have terminalPhase : quarterPhase secondEdge secondEdge.stop = quarterPhase firstEdge firstEdge.stop :=
    (congrArg (quarterPhase secondEdge) (second.stop_eq.symm.trans upper.symm)).trans
      ((phases _ ⟨first.interval.valid, Basic.le_refl _⟩).trans
        (congrArg (quarterPhase firstEdge) first.stop_eq))
  have raw : secondEdge.doubledWinding = firstEdge.doubledWinding := by
    have firstRaw := first.raw_eq
    have secondRaw := second.raw_eq
    omega0
  refine ⟨initial, terminal, crossings, initialPhase, terminalPhase, raw, ?_⟩
  apply Lifted.compose_left_cancel
    (Lifted.positiveTurn second.traversal.positive (Direction.transport change first.traversal.initial.direction))
  have reading := second.traversal.initial_compose_turn
  rewrite [initial, terminal, crossings] at reading
  have transported := congrArg (Lifted.transport change changePositive second.traversal.positive)
    first.traversal.initial_compose_turn
  rewrite [Lifted.transport_compose, Lifted.transport_positiveTurn, Lifted.transport_compose,
    Lifted.transport_positiveTurn, Lifted.transport_integerTurns] at transported
  exact reading.trans transported.symm

/-- A whole original path that remains a positive multiple of one ray has zero retained cut crossings.

The same independently computed cover supplies zero exclusion. Genuine
all-time positive scaling fixes its imaginary-coordinate sign, including
axis rays and the original half-open cut; no count or turn is assumed.
-/
public theorem crossings_of_positive_ray {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (point : Pair Rational parameter) (factor : Rational → Rational)
    (positive : ∀ time, comparison.interval.Contains time → 0 < factor time)
    (values : ∀ time, comparison.interval.Contains time →
      value edge parameter time = Pair.scale (factor time) point) : comparison.traversal.crossings = 0 := by
  apply comparison.traversal.crossings_eq.trans
  apply comparison.traversal.cover.crossings_eq_zero_of_imaginary_sign (Sign.ofCoordinate point.im)
  intro time inside
  have imaginary := congrArg Pair.im (values time inside)
  change edge.imagPart.eval time = factor time * point.im at imaginary
  exact (congrArg Sign.ofCoordinate imaginary).trans (ofCoordinate_mul_pos_left _ _ (positive time inside))

/-- Positive motion along one whole original ray has zero complete lifted turn.

The original endpoint samples keep their own normalization caches.
Their true positive ratio identifies the directions, while the same
cover's geometric sign law independently gives zero cut crossings.
-/
public theorem turn_of_positive_ray {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (point : Pair Rational parameter) (factor : Rational → Rational)
    (positive : ∀ time, comparison.interval.Contains time → 0 < factor time)
    (values : ∀ time, comparison.interval.Contains time →
      value edge parameter time = Pair.scale (factor time) point) :
    comparison.traversal.turn = Lifted.zero comparison.traversal.positive := by
  have lower : comparison.interval.Contains comparison.interval.lower :=
    ⟨Basic.le_refl _, comparison.interval.valid⟩
  have upper : comparison.interval.Contains comparison.interval.upper :=
    ⟨comparison.interval.valid, Basic.le_refl _⟩
  have scaled : value edge parameter comparison.interval.upper =
      Pair.scale (factor comparison.interval.upper / factor comparison.interval.lower)
        (value edge parameter comparison.interval.lower) := by
    rewrite [values _ upper, values _ lower, Pair.scale_scale,
      Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (positive _ lower).ne']
    rfl
  have closed := Sample.direction_eq_of_positive_scale comparison.traversal.initial
    comparison.traversal.terminal _ (Field.div_pos_direct (positive _ upper) (positive _ lower)) scaled
  exact (comparison.traversal.turn_of_closed closed).trans
    (congrArg (Lifted.integerTurns comparison.traversal.positive)
      (comparison.crossings_of_positive_ray point factor positive values))

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
