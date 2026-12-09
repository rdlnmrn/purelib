module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction.Order.Field

/-!
# A rational point between strictly ordered coherent channels

A paid refinement of the first original state supplies a rational reading.
Its real coordinate plus half the original positive gap gives an exact rational
channel strictly between the two original inputs.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence.Observation (Request)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The squared semantic allowance paid before choosing the rational point. -/
@[expose] def betweenBudget {first second : CoherentNamed} (original : Strict first second) : Rational :=
  (original.gap / 4) ^ 2 / 8

/-- The original positive gap makes the finite refinement budget positive. -/
theorem betweenBudget_positive {first second : CoherentNamed} (original : Strict first second) :
    0 < original.betweenBudget :=
  Bounds.Quarter.eighth_pos (Arithmetic.pow_pos_direct
    (Bounds.Quarter.quarter_pos original.positive) 2)

/-- An exact rational between two original strictly ordered coherent channels.

The first input's actual paid observation determines the rational coordinate.
Both strict comparisons retain the original endpoints and use the same exact
real Gaussian channel for their shared rational point.
-/
structure Between {first second : CoherentNamed} (original : Strict first second) where
  /-- The actual paid observation of the original first retained state. -/
  request : Request (first.based original.firstState) original.betweenBudget
  /-- The retained request is computed once from the original gap and first state. -/
  request_eq : request = Request.build (first.based original.firstState) original.betweenBudget
    original.betweenBudget_positive
  /-- The rational point determined by that observation and the original gap. -/
  point : Rational
  /-- The point is the actual observed real coordinate plus half the original gap. -/
  point_eq : point = request.reading.value.re + original.gap / 2
  /-- The original first channel lies strictly before the same exact rational channel. -/
  left : Strict first (Coherence.exact (⟨point, 0⟩ : Canonical))
  /-- The left comparison uses the same retained paid original input state. -/
  left_state : left.firstState = request.reading.state.source
  /-- The same exact rational channel lies strictly before the original second channel. -/
  right : Strict (Coherence.exact (⟨point, 0⟩ : Canonical)) second
  /-- The right comparison retains the original second input state. -/
  right_state : right.secondState = original.secondState

constructive_injectivity Between

/-- Construct an exact rational point and both strict comparisons from one original gap.

One finite request pays the first operand's semantic allowance. Coherence
bounds every candidate's displacement from the same observed reading by one
quarter of the original gap; the original pairwise bound supplies the other
side. Neither a completed point nor a separately chosen endpoint is used.
-/
def between {first second : CoherentNamed} (original : Strict first second) : Between original := by
  let request := Request.build (first.based original.firstState) original.betweenBudget
    original.betweenBudget_positive
  let point := request.reading.value.re + original.gap / 2
  let exactChannel := Coherence.exact (⟨point, 0⟩ : Canonical)
  have quarterPositive := Bounds.Quarter.quarter_pos original.positive
  have observedPossible : first.name.process.Possible original.firstState request.reading.value :=
    request.reading.state.persists request.reading.possible
  have paid : first.coherent.allowance request.reading.state.source < original.betweenBudget :=
    request.allowance_lt
  have displacement : ∀ {value : Canonical}, first.name.process.Possible request.reading.state.source value →
      value.re - request.reading.value.re ≤ original.gap / 4 := by
    intro value possible
    have close := first.coherent.possible_close possible request.reading.possible
    have square : (value.re - request.reading.value.re) ^ 2 ≤ (original.gap / 4) ^ 2 := by
      calc
        _ ≤ Basic.normSq (value - request.reading.value) := Coordinates.re_sub_sq_le_basic_normSq _ _
        _ ≤ 4 * (first.coherent.allowance request.reading.state.source +
            first.coherent.allowance request.reading.state.source) := close
        _ ≤ 4 * (original.betweenBudget + original.betweenBudget) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct paid.le paid.le) (by decide)
        _ = (original.gap / 4) ^ 2 := Bounds.Quarter.eight_eighths _
    exact (Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le square).2
  have quarterLe : original.gap / 4 ≤ original.gap - original.gap / 2 := by
    have shifted := Arithmetic.add_le_add_right_direct quarterPositive.le (original.gap / 4)
    have twice := Bounds.Quarter.half_mul_two original.gap
    calc
      original.gap / 4 = 0 + original.gap / 4 := by ring1
      _ ≤ original.gap / 4 + original.gap / 4 := shifted
      _ = original.gap / 2 := Bounds.Quarter.two_quarters original.gap
      _ = (original.gap / 2) * 2 - original.gap / 2 := by ring1
      _ = original.gap - original.gap / 2 := by rewrite [twice]; rfl
  let left : Strict first exactChannel := by
    refine ⟨request.reading.state.source, ?_, exactChannel.name.state, (fun possible => possible),
      original.gap / 4, quarterPositive, ?_⟩
    · intro value possible
      exact original.firstPersists (request.reading.state.persists possible)
    · intro x y firstPossible exactPossible
      change y = (⟨point, 0⟩ : Canonical) at exactPossible
      subst y
      have bounded := displacement firstPossible
      have shifted := Arithmetic.sub_le_sub_left_direct bounded
        (original.gap / 4 + original.gap / 4)
      have half := Bounds.Quarter.two_quarters original.gap
      calc
        original.gap / 4 = (original.gap / 4 + original.gap / 4) - original.gap / 4 := by ring1
        _ ≤ (original.gap / 4 + original.gap / 4) - (x.re - request.reading.value.re) := shifted
        _ = (⟨point, 0⟩ : Canonical).re - x.re := by rewrite [half]; dsimp only [point]; ring1
  let right : Strict exactChannel second := by
    refine ⟨exactChannel.name.state, (fun possible => possible), original.secondState, original.secondPersists,
      original.gap / 4, quarterPositive, ?_⟩
    intro x y exactPossible secondPossible
    change x = (⟨point, 0⟩ : Canonical) at exactPossible
    subst x
    have bound := original.lower observedPossible secondPossible
    have shifted := Arithmetic.sub_le_sub_direct bound (le_rfl : original.gap / 2 ≤ original.gap / 2)
    calc
      original.gap / 4 ≤ original.gap - original.gap / 2 := quarterLe
      _ ≤ (y.re - request.reading.value.re) - original.gap / 2 := shifted
      _ = y.re - (⟨point, 0⟩ : Canonical).re := by dsimp only [point]; ring1
  exact ⟨request, rfl, point, rfl, left, rfl, right, rfl⟩

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Every original first-state candidate retained by `between` is within its original gap of the rational point.

The bound uses the actual paid observation and its retained source state. It
is squared and includes the boundary; it does not select a completed endpoint.
-/
theorem between_distance_sq {first second : CoherentNamed} (original : Strict first second)
    {value : Canonical}
    (possible : first.name.process.Possible original.between.request.reading.state.source value) :
    (value.re - original.between.point) ^ 2 ≤ original.gap ^ 2 := by
  let middle := original.between
  let observed := middle.request.reading.value
  have quarterPositive := Bounds.Quarter.quarter_pos original.positive
  have paid := middle.request.allowance_lt
  have close := first.coherent.possible_close possible middle.request.reading.possible
  have square : (value.re - observed.re) ^ 2 ≤ (original.gap / 4) ^ 2 := by
    calc
      _ ≤ Basic.normSq (value - observed) := Coordinates.re_sub_sq_le_basic_normSq _ _
      _ ≤ 4 * (first.coherent.allowance middle.request.reading.state.source +
          first.coherent.allowance middle.request.reading.state.source) := close
      _ ≤ 4 * (original.betweenBudget + original.betweenBudget) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct paid.le paid.le) (by decide)
      _ = (original.gap / 4) ^ 2 := Bounds.Quarter.eight_eighths _
  have signed := Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le square
  have negativeDisplacement : -(value.re - observed.re) ≤ original.gap / 4 := by
    have reversed := Arithmetic.neg_le_neg_direct signed.1
    calc
      _ ≤ -( -(original.gap / 4)) := reversed
      _ = original.gap / 4 := by ring1
  have quarterLeHalf : original.gap / 4 ≤ original.gap / 2 := by
    have shifted := Arithmetic.add_le_add_right_direct quarterPositive.le (original.gap / 4)
    calc
      original.gap / 4 = 0 + original.gap / 4 := by ring1
      _ ≤ original.gap / 4 + original.gap / 4 := shifted
      _ = original.gap / 2 := Bounds.Quarter.two_quarters original.gap
  have pointUpper : middle.point - value.re ≤ original.gap := by
    have shifted := Arithmetic.add_le_add_direct
      (show original.gap / 2 ≤ original.gap / 2 from le_rfl) negativeDisplacement
    have halfBound := Arithmetic.add_le_add_direct
      (show original.gap / 2 ≤ original.gap / 2 from le_rfl) quarterLeHalf
    calc
      middle.point - value.re = original.gap / 2 + -(value.re - observed.re) := by
        rw [middle.point_eq]
        ring1
      _ ≤ original.gap / 2 + original.gap / 4 := shifted
      _ ≤ original.gap / 2 + original.gap / 2 := halfBound
      _ = original.gap := by
        calc
          _ = (original.gap / 2) * 2 := by ring1
          _ = original.gap := Bounds.Quarter.half_mul_two original.gap
  have firstPossible : first.name.process.Possible middle.left.firstState value := by
    rw [middle.left_state]
    exact possible
  have exactPossible : (Coherence.exact (⟨middle.point, 0⟩ : Canonical)).name.process.Possible
      middle.left.secondState (⟨middle.point, 0⟩ : Canonical) := by
    change (⟨middle.point, 0⟩ : Canonical) = ⟨middle.point, 0⟩
    rfl
  have positiveDifference : 0 ≤ middle.point - value.re :=
    middle.left.positive.le.trans (middle.left.lower firstPossible exactPossible)
  have squared := Arithmetic.pow_le_pow_direct positiveDifference pointUpper 2
  calc
    (value.re - middle.point) ^ 2 = (middle.point - value.re) ^ 2 := by ring1
    _ ≤ original.gap ^ 2 := squared

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Data.Rat.Fraction (Rational)

/-- Retain the original two states while lowering their positive displayed gap.

The new gap is required to be positive and no larger than the original gap;
the original pairwise candidate bound supplies the new one directly.
-/
@[expose] def withGap {first second : CoherentNamed} (original : Strict first second)
    (gap : Rational) (positive : 0 < gap) (bounded : gap ≤ original.gap) : Strict first second :=
  { firstState := original.firstState
    firstPersists := original.firstPersists
    secondState := original.secondState
    secondPersists := original.secondPersists
    gap := gap
    positive := positive
    lower := fun firstPossible secondPossible => bounded.trans (original.lower firstPossible secondPossible) }

/-- Reducing a gap preserves both original process states and the displayed replacement gap. -/
theorem withGap_readback {first second : CoherentNamed} (original : Strict first second)
    (gap : Rational) (positive : 0 < gap) (bounded : gap ≤ original.gap) :
    (original.withGap gap positive bounded).firstState = original.firstState ∧
      (original.withGap gap positive bounded).secondState = original.secondState ∧
      (original.withGap gap positive bounded).gap = gap := ⟨rfl, rfl, rfl⟩

/-- The retained rational point for a smaller gap is within that gap of the paid first-state candidates. -/
theorem withGap_between_distance_sq {first second : CoherentNamed} (original : Strict first second)
    (gap : Rational) (positive : 0 < gap) (bounded : gap ≤ original.gap)
    {value : Purelib.Data.Gaussian.Basic.Canonical}
    (possible : first.name.process.Possible
      (original.withGap gap positive bounded).between.request.reading.state.source value) :
    (value.re - (original.withGap gap positive bounded).between.point) ^ 2 ≤ gap ^ 2 := by
  exact (original.withGap gap positive bounded).between_distance_sq possible

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A smaller original endpoint gap and its same retained between-point request. -/
structure NearFirst {first second : CoherentNamed} (original : Strict first second) where
  /-- The positive gap used by the retained request. -/
  gap : Fraction.Rational
  /-- The retained gap is positive. -/
  positive : 0 < gap
  /-- The retained gap fits the original endpoint separation. -/
  bound : gap ≤ original.gap
  /-- The actual strict order used by the between request. -/
  reduced : Strict first second
  /-- The reduced order keeps the same original endpoint states and chosen gap. -/
  reduced_eq : reduced = original.withGap gap positive bound
  /-- The actual interior rational point and its original endpoint comparisons. -/
  between : reduced.Between
  /-- The retained point is the original reduced-order request. -/
  between_eq : between = reduced.between

constructive_injectivity NearFirst

/-- Two near-endpoint views using a shared quarter-gap order are strictly separated.

The right view belongs to the reflected original endpoints. The proof uses
both retained between-point requests and the original endpoint order; it does
not inspect the construction that chose either point.
-/
theorem near_separated {first second : CoherentNamed} (original small : Strict first second)
    (firstState : small.firstState = original.firstState) (secondState : small.secondState = original.secondState)
    (smallGap : small.gap ≤ original.gap / 4) (left : NearFirst small)
    (rightOrder : Strict second.neg first.neg) (rightOrderEq : rightOrder = small.reverseNeg)
    (right : NearFirst rightOrder) :
    left.between.point < -right.between.point := by
  let firstReading := left.between.request.reading.value
  let negativeReading := right.between.request.reading.value
  have leftState : left.reduced.firstState = original.firstState := by
    calc
      _ = (small.withGap left.gap left.positive left.bound).firstState :=
        congrArg (fun value : Strict first second => value.firstState) left.reduced_eq
      _ = small.firstState := rfl
      _ = original.firstState := firstState
  have leftPresent : first.name.process.Possible original.firstState firstReading := by
    have present := left.between.request.reading.state.persists left.between.request.reading.possible
    change first.name.process.Possible left.reduced.firstState firstReading at present
    exact (congrArg (fun state => first.name.process.Possible state firstReading) leftState).mp present
  have rightState : right.reduced.firstState = original.secondState := by
    rw [right.reduced_eq]
    change rightOrder.firstState = original.secondState
    rw [rightOrderEq]
    exact secondState
  have negativePresent : second.neg.name.process.Possible original.secondState negativeReading := by
    have present := right.between.request.reading.state.persists right.between.request.reading.possible
    change second.neg.name.process.Possible right.reduced.firstState negativeReading at present
    exact (congrArg (fun state => second.neg.name.process.Possible state negativeReading) rightState).mp present
  change ∃ source : Canonical, second.name.process.Possible original.secondState source ∧
    negativeReading = -source at negativePresent
  obtain ⟨secondReading, rightPresent, negativeEq⟩ := negativePresent
  have orderBound := original.lower leftPresent rightPresent
  have quarterPositive := Bounds.Quarter.quarter_pos original.positive
  have leftGap : left.gap ≤ original.gap / 4 := left.bound.trans smallGap
  have leftSquaredGap := Arithmetic.pow_le_pow_direct left.positive.le leftGap 2
  have leftDistance : (firstReading.re - left.between.point) ^ 2 ≤ (original.gap / 4) ^ 2 := by
    have distance := left.reduced.between_distance_sq left.reduced.between.request.reading.possible
    have gapEq : left.reduced.gap = left.gap := by
      calc
        _ = (small.withGap left.gap left.positive left.bound).gap :=
          congrArg (fun value : Strict first second => value.gap) left.reduced_eq
        _ = left.gap := rfl
    have squareEq := congrArg (fun gap : Fraction.Rational => gap ^ 2) gapEq
    rw [← left.between_eq, squareEq] at distance
    exact distance.trans leftSquaredGap
  have rightGap : right.gap ≤ original.gap / 4 := by
    calc
      right.gap ≤ rightOrder.gap := right.bound
      _ = small.reverseNeg.gap := congrArg (fun value : Strict second.neg first.neg => value.gap) rightOrderEq
      _ = small.gap := rfl
      _ ≤ original.gap / 4 := smallGap
  have rightSquaredGap := Arithmetic.pow_le_pow_direct right.positive.le rightGap 2
  have rightDistance : (secondReading.re - (-right.between.point)) ^ 2 ≤ (original.gap / 4) ^ 2 := by
    have distance := right.reduced.between_distance_sq right.reduced.between.request.reading.possible
    have gapEq : right.reduced.gap = right.gap := by
      calc
        _ = (rightOrder.withGap right.gap right.positive right.bound).gap :=
          congrArg (fun value : Strict second.neg first.neg => value.gap) right.reduced_eq
        _ = right.gap := rfl
    have squareEq := congrArg (fun gap : Fraction.Rational => gap ^ 2) gapEq
    rw [← right.between_eq, squareEq] at distance
    change (negativeReading.re - right.between.point) ^ 2 ≤ right.gap ^ 2 at distance
    rw [negativeEq] at distance
    calc
      _ = ((-secondReading).re - right.between.point) ^ 2 := by
        change (secondReading.re - -right.between.point) ^ 2 =
          (-secondReading.re - right.between.point) ^ 2
        ring1
      _ ≤ right.gap ^ 2 := distance
      _ ≤ (original.gap / 4) ^ 2 := rightSquaredGap
  have leftBounds := Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le leftDistance
  have rightBounds := Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le rightDistance
  have leftDifference : left.between.point - firstReading.re ≤ original.gap / 4 := by
    have reversed := Arithmetic.neg_le_neg_direct leftBounds.1
    calc
      _ = -(firstReading.re - left.between.point) := by ring1
      _ ≤ -(-(original.gap / 4)) := reversed
      _ = original.gap / 4 := by ring1
  have afterLeft := Arithmetic.sub_le_sub_direct orderBound leftDifference
  have afterRight := Arithmetic.sub_le_sub_direct afterLeft rightBounds.2
  have halfPositive : 0 < original.gap / 2 := Fraction.Order.Field.div_pos_direct original.positive (by decide)
  have differencePositive : 0 < (-right.between.point) - left.between.point := by
    apply halfPositive.trans_le
    calc
      original.gap / 2 = original.gap - original.gap / 4 - original.gap / 4 := by
        have half := Bounds.Quarter.half_mul_two original.gap
        have quarters := Bounds.Quarter.two_quarters original.gap
        calc
          _ = (original.gap / 2) * 2 - (original.gap / 4 + original.gap / 4) := by rw [quarters]; ring1
          _ = original.gap - original.gap / 4 - original.gap / 4 := by rw [half]; ring1
      _ ≤ (secondReading.re - firstReading.re) -
          (left.between.point - firstReading.re) - (secondReading.re - (-right.between.point)) := afterRight
      _ = (-right.between.point) - left.between.point := by ring1
  exact Arithmetic.lt_of_sub_pos_direct differencePositive

open Purelib.Data.Gaussian.Basic (Canonical)

/-- A strictly interior rational bracket with a paid displacement at each original endpoint.

Every reading in each retained comparison state is within its requested coordinate distance of the new endpoint. -/
structure InteriorBracket (first second : CoherentNamed) (leftRadius rightRadius : Fraction.Rational) where
  /-- The two exact rational endpoints. -/
  span : Interval.Bounds
  /-- The rational endpoints are strictly separated. -/
  separated : span.lower < span.upper
  /-- The first channel lies strictly below the lower endpoint. -/
  left : Strict first (Coherence.exact (⟨span.lower, 0⟩ : Canonical))
  /-- The upper endpoint lies strictly below the second channel. -/
  right : Strict (Coherence.exact (⟨span.upper, 0⟩ : Canonical)) second
  /-- The paid first-state candidates stay close to the lower endpoint. -/
  lower_close : ∀ {z}, first.name.process.Possible left.firstState z → (z.re - span.lower) ^ 2 ≤ leftRadius ^ 2
  /-- The paid second-state candidates stay close to the upper endpoint. -/
  upper_close : ∀ {z}, second.name.process.Possible right.secondState z → (z.re - span.upper) ^ 2 ≤ rightRadius ^ 2

constructive_injectivity InteriorBracket

/-- Choose interior rational endpoints at independently requested distances with one observation on each side. -/
def interiorBracket {first second : CoherentNamed} (order : Strict first second)
    {leftRadius rightRadius : Fraction.Rational} (leftPos : 0 < leftRadius) (rightPos : 0 < rightRadius) :
    InteriorBracket first second leftRadius rightRadius := by
  let small := order.withGap (order.gap / 4) (Bounds.Quarter.quarter_pos order.positive)
    (Bounds.Quarter.quarter_lt_self order.positive).le
  let near {a b : CoherentNamed} (h : Strict a b) (radius : Fraction.Rational) (positive : 0 < radius) :
      NearFirst h :=
    let gap := min radius h.gap
    let pos := Fraction.Order.Basic.lt_min positive h.positive
    let bound := Fraction.Order.Basic.min_le_right radius h.gap
    let reduced := h.withGap gap pos bound
    ⟨gap, pos, bound, reduced, rfl, reduced.between, rfl⟩
  let lo := near small leftRadius leftPos
  let hi := near small.reverseNeg rightRadius rightPos
  have separated := order.near_separated small rfl rfl (le_refl _) lo small.reverseNeg rfl hi
  let right : Strict (Coherence.exact (⟨-hi.between.point, 0⟩ : Canonical)) second := {
    firstState := ()
    firstPersists := fun h => h
    secondState := hi.between.request.reading.state.source
    secondPersists := by
      intro z hz
      have negative : second.neg.name.process.Possible hi.reduced.firstState (-z) :=
        hi.between.request.reading.state.persists (show second.neg.name.process.Possible
          hi.between.request.reading.state.source (-z) from ⟨z, hz, rfl⟩)
      obtain ⟨v, member, same⟩ := negative
      have original := (neg_neg z).symm.trans ((congrArg Neg.neg same).trans (neg_neg v))
      exact original.symm ▸ order.secondPersists member
    gap := hi.between.left.gap
    positive := hi.between.left.positive
    lower := by
      intro x y hx hy
      change x = _ at hx
      subst x
      have possible : second.neg.name.process.Possible hi.between.left.firstState (-y) :=
        hi.between.left_state.symm ▸ (show second.neg.name.process.Possible hi.between.request.reading.state.source (-y)
          from ⟨y, hy, rfl⟩)
      have bound := hi.between.left.lower possible (y := ⟨hi.between.point, 0⟩) rfl
      exact bound.trans_eq (by change hi.between.point - -y.re = y.re - -hi.between.point; ring1) }
  refine ⟨⟨lo.between.point, -hi.between.point, separated.le⟩, separated, lo.between.left, right, ?_, ?_⟩
  · intro z hz
    have paid := lo.reduced.between_distance_sq (lo.between.left_state ▸ hz)
    exact paid.trans (Arithmetic.pow_le_pow_direct lo.positive.le (Fraction.Order.Basic.min_le_left ..) 2)
  · intro z hz
    have possible : second.neg.name.process.Possible hi.between.request.reading.state.source (-z) := ⟨z, hz, rfl⟩
    have paid := hi.reduced.between_distance_sq possible
    exact (by change (z.re - -hi.between.point) ^ 2 = (-z.re - hi.between.point) ^ 2; ring1 :
      (z.re - -hi.between.point) ^ 2 = ((-z).re - hi.between.point) ^ 2).trans_le
      (paid.trans (Arithmetic.pow_le_pow_direct hi.positive.le (Fraction.Order.Basic.min_le_left ..) 2))

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

end
