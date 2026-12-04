module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Order
public import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
public import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Exact transport of signed lifted turns

A positive retained parameter factor transports the actual normalized
direction and keeps the signed integer winding. The original carry-preserving
direction map supplies composition, inverse and order laws. Reciprocal and
composed maps retain the original source and target parameters.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Algebra.Quadratic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {source middle target : Rational}

/-- Transport the actual direction by the retained positive factor and keep its original signed winding. -/
@[expose] def transport (change : Pair.ParameterMap Rational source target) (_positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) : Lifted target :=
  ⟨targetPositive, Direction.transport change turn.direction, turn.winding⟩

/-- Equal retained parameter maps give equal actual transported turns with their original positivity certificates. -/
theorem transport_eq_of_map_eq (first second : Pair.ParameterMap Rational source target)
    (first_positive : 0 < first.factor) (second_positive : 0 < second.factor)
    (target_positive : 0 < target) (value : Lifted source) (same : first = second) :
    transport first first_positive target_positive value = transport second second_positive target_positive value := by
  cases same
  rfl

/-- The original unit-factor map retains every signed turn and both coordinates in its same parameter. -/
theorem transport_identity (parameter : Rational) (oneNonzero : (1 : Rational) ≠ 0)
    (positive : 0 < parameter) (turn : Lifted parameter) :
    transport (Pair.ParameterMap.identity parameter oneNonzero)
      (by change (0 : Rational) < 1; decide) positive turn = turn := by
  apply ext
  · apply Direction.ext
    change Direction.normalizedPair ((Pair.ParameterMap.identity parameter oneNonzero).apply turn.direction.value) =
      turn.direction.value
    rewrite [Pair.ParameterMap.identity_apply]
    exact congrArg Direction.value (Direction.ofPair_value turn.direction)
  · rfl

/-- A positive retained map from a positive parameter to itself preserves the same complete signed turn.

The actual parameter equation and nonzero factor sum identify its map with
the original unit map. This derives identity transport without choosing a
sign or assuming a desired direction or winding equation.
-/
theorem transport_same_parameter {parameter : Rational}
    (change : Pair.ParameterMap Rational parameter parameter) (changePositive : 0 < change.factor)
    (positive : 0 < parameter) (turn : Lifted parameter) :
    transport change changePositive positive turn = turn := by
  let identity := Pair.ParameterMap.identity parameter (by decide : (1 : Rational) ≠ 0)
  have same : change = identity := Pair.ParameterMap.ext_of_sum_ne_zero change identity positive.ne'
    (Arithmetic.add_pos_of_pos_of_nonneg_direct changePositive (by decide : (0 : Rational) ≤ 1)).ne'
  exact (transport_eq_of_map_eq change identity changePositive
    (by change (0 : Rational) < 1; decide) positive turn same).trans
    (transport_identity parameter (by decide) positive turn)

/-- Positive parameter transport retains the original signed integer winding literally. -/
theorem transport_winding (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) :
    (transport change positive targetPositive turn).winding = turn.winding := rfl

/-- Reciprocal positive transport recovers the original lifted turn with its original parameter and winding. -/
theorem transport_inverse (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) :
    transport change.inverse (Field.inv_pos_direct positive) turn.positive
      (transport change positive targetPositive turn) = turn :=
  ext (Direction.transport_inverse change turn.direction) rfl

/-- Successive positive transports use the composed retained factor and preserve the same signed winding. -/
theorem transport_parameters_compose (first : Pair.ParameterMap Rational source middle)
    (second : Pair.ParameterMap Rational middle target) (firstPositive : 0 < first.factor)
    (secondPositive : 0 < second.factor) (middlePositive : 0 < middle) (targetPositive : 0 < target)
    (turn : Lifted source) :
    transport (first.compose second) (Arithmetic.mul_pos_direct secondPositive firstPositive) targetPositive turn =
      transport second secondPositive targetPositive (transport first firstPositive middlePositive turn) :=
  ext (Direction.transport_compose first second turn.direction) rfl

/-- Positive parameter transport preserves exact lifted composition, including its computed branch carry. -/
theorem transport_compose (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (left right : Lifted source) :
    transport change positive targetPositive (compose left right) =
      compose (transport change positive targetPositive left) (transport change positive targetPositive right) := by
  apply ext
  · exact Direction.transport_multiply change left.positive targetPositive left.direction right.direction
  · change left.winding + right.winding + Direction.carry left.positive left.direction right.direction =
      left.winding + right.winding +
        Direction.carry targetPositive (Direction.transport change left.direction)
          (Direction.transport change right.direction)
    rewrite [Direction.carry_transport change positive left.positive targetPositive left.direction right.direction]
    rfl

/-- Positive transport preserves the included zero turn. -/
theorem transport_zero (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) :
    transport change positive targetPositive (zero sourcePositive) = zero targetPositive :=
  ext (Direction.transport_one change) rfl

/-- A canonical positive turn transports to the canonical positive turn of its actual target direction. -/
theorem transport_positiveTurn (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (direction : Direction source) :
    transport change positive targetPositive (positiveTurn sourcePositive direction) =
      positiveTurn targetPositive (Direction.transport change direction) := rfl

/-- Every signed complete-turn count keeps its integer and included initial direction under positive transport. -/
theorem transport_integerTurns (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (winding : Int) :
    transport change positive targetPositive (integerTurns sourcePositive winding) =
      integerTurns targetPositive winding :=
  ext (Direction.transport_one change) rfl

/-- Positive transport preserves the canonical half turn in the target's original parameter. -/
theorem transport_halfTurn (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) :
    transport change positive targetPositive (halfTurn sourcePositive) = halfTurn targetPositive := by
  apply ext
  · change Direction.transport change Direction.one.opposite = Direction.one.opposite
    rewrite [Direction.transport_opposite, Direction.transport_one]
    rfl
  · rfl

/-- Positive transport preserves one full turn and its nonzero integer winding. -/
theorem transport_fullTurn (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) :
    transport change positive targetPositive (fullTurn sourcePositive) = fullTurn targetPositive :=
  transport_integerTurns change positive sourcePositive targetPositive 1

/-- Signed reversal of an original lifted turn commutes with its positive parameter transport. -/
theorem transport_inverse_eq (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) :
    transport change positive targetPositive turn.inverse =
      (transport change positive targetPositive turn).inverse := by
  apply compose_left_cancel (transport change positive targetPositive turn)
  calc
    _ = transport change positive targetPositive (compose turn turn.inverse) :=
      (transport_compose change positive targetPositive turn turn.inverse).symm
    _ = transport change positive targetPositive (zero turn.positive) :=
      congrArg (transport change positive targetPositive) (compose_inverse turn)
    _ = zero targetPositive := transport_zero change positive turn.positive targetPositive
    _ = _ := (compose_inverse (transport change positive targetPositive turn)).symm

/-- Positive transport commutes with each finite natural repetition of the retained turn. -/
theorem transport_naturalMultiple (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) (count : Nat) :
    transport change positive targetPositive (naturalMultiple turn count) =
      naturalMultiple (transport change positive targetPositive turn) count := by
  induction count with
  | zero => exact transport_zero change positive turn.positive targetPositive
  | succ count inductionHypothesis =>
      change transport change positive targetPositive (compose (naturalMultiple turn count) turn) =
        compose (naturalMultiple (transport change positive targetPositive turn) count)
          (transport change positive targetPositive turn)
      rewrite [transport_compose, inductionHypothesis]
      rfl

/-- Positive transport commutes with arbitrary signed integer multiples, including negative windings. -/
theorem transport_multiple (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (turn : Lifted source) (count : Int) :
    transport change positive targetPositive (multiple turn count) =
      multiple (transport change positive targetPositive turn) count := by
  cases count with
  | ofNat count => exact transport_naturalMultiple change positive targetPositive turn count
  | negSucc count =>
      change transport change positive targetPositive (naturalMultiple turn (count + 1)).inverse =
        (naturalMultiple (transport change positive targetPositive turn) (count + 1)).inverse
      rewrite [transport_inverse_eq, transport_naturalMultiple]
      rfl

/-- Positive parameter transport preserves and reflects strict order on the actual signed lifted turns. -/
theorem before_transport_iff (change : Pair.ParameterMap Rational source target) (positive : 0 < change.factor)
    (targetPositive : 0 < target) (left right : Lifted source) :
    Before (transport change positive targetPositive left) (transport change positive targetPositive right) ↔
      Before left right := by
  constructor
  · intro ordered
    rcases ordered with winding | ⟨same, directions⟩
    · exact .inl winding
    · exact .inr ⟨same, (Direction.before_transport_iff change positive left.direction right.direction).mp directions⟩
  · intro ordered
    rcases ordered with winding | ⟨same, directions⟩
    · exact .inl winding
    · exact .inr ⟨same, (Direction.before_transport_iff change positive left.direction right.direction).mpr directions⟩

/-- Equal parameter indices preserve the same signed half-unit complement of heterogeneously equal actual turns.

Equality elimination changes only the index. Both supplied turns, positive
parameter certificates and the same signed count remain retained; no new
turn, normalization or path is constructed.
-/
theorem half_complement_heq {source target : Rational} (sameParameter : source = target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (count : Int)
    (actual : Lifted target) (retained : Lifted source) (same : HEq actual retained) :
    HEq (compose (multiple (halfTurn targetPositive) count) actual.inverse)
      (compose (multiple (halfTurn sourcePositive) count) retained.inverse) := by
  cases sameParameter
  have retainedReading : actual = retained := eq_of_heq same
  have inverseReading := congrArg Lifted.inverse retainedReading
  exact heq_of_eq (congrArg (compose (multiple (halfTurn sourcePositive) count)) inverseReading)

/-- An actual turn heterogeneously equal to the same integer turn has its exact reading at an equal parameter index. -/
theorem integerTurns_eq_of_heq {source target : Rational} (sameParameter : source = target)
    (sourcePositive : 0 < source) (targetPositive : 0 < target) (count : Int) (actual : Lifted target)
    (same : HEq actual (integerTurns sourcePositive count)) : actual = integerTurns targetPositive count := by
  cases sameParameter
  exact eq_of_heq same

end Purelib.Geometry.Rational.Plane.Turn.Lifted
