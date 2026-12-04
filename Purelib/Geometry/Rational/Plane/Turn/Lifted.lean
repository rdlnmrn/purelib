module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exact lifted rational turns

A turn retains its original positive quadratic parameter, normalized direction
and signed integer winding. Composition computes one projected product and
uses that same product to decide the half-open branch carry. The derived carry
cocycle supplies the group laws without identifying complete turns with zero.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn

open Purelib.Data.Rat.Fraction (Rational)

set_option genInjectivity false in
/-- A normalized directed turn and signed winding in its original positive quadratic parameter. -/
structure Lifted (parameter : Rational) where
  /-- Positivity of the retained original parameter. -/
  positive : 0 < parameter
  /-- The actual projected normalized direction in that parameter. -/
  direction : Direction parameter
  /-- The signed number of complete turns preceding the projected direction. -/
  winding : Int

constructive_injectivity Lifted

namespace Lifted

variable {parameter : Rational}

/-- Equality of direction and signed winding determines the retained lifted turn. -/
@[ext] theorem ext {left right : Lifted parameter}
    (direction : left.direction = right.direction) (winding : left.winding = right.winding) : left = right := by
  cases left
  cases right
  cases direction
  cases winding
  rfl

/-- The canonical turn from the included positive-real ray to the supplied direction. -/
@[expose] def positiveTurn (positive : 0 < parameter) (direction : Direction parameter) : Lifted parameter :=
  ⟨positive, direction, 0⟩

/-- A signed integer number of complete turns with the original positive parameter. -/
@[expose] def integerTurns (positive : 0 < parameter) (winding : Int) : Lifted parameter :=
  ⟨positive, Direction.one, winding⟩

/-- The included initial ray with zero signed winding. -/
@[expose] def zero (positive : 0 < parameter) : Lifted parameter := integerTurns positive 0

/-- The canonical positive half turn terminating at the negative real ray. -/
@[expose] def halfTurn (positive : 0 < parameter) : Lifted parameter :=
  positiveTurn positive Direction.one.opposite

/-- One positive complete turn with the same projected direction as zero. -/
@[expose] def fullTurn (positive : 0 < parameter) : Lifted parameter := integerTurns positive 1

/-- Compose using one retained projected product and its actual half-open branch crossing. -/
@[expose] def compose (left right : Lifted parameter) : Lifted parameter :=
  let product := Direction.multiply left.positive left.direction right.direction
  let crossing := Direction.branchCarry left.direction product
  ⟨left.positive, product, left.winding + right.winding + crossing⟩

/-- Composition projects to the product of the two original directions. -/
theorem compose_direction (left right : Lifted parameter) :
    (compose left right).direction = Direction.multiply left.positive left.direction right.direction := rfl

/-- Composition adds the signed windings and the derived carry of the actual projected product. -/
theorem compose_winding (left right : Lifted parameter) :
    (compose left right).winding =
      left.winding + right.winding + Direction.carry left.positive left.direction right.direction := rfl

/-- Lifted composition is associative by the derived integer carry cocycle. -/
theorem compose_assoc (first middle last : Lifted parameter) :
    compose (compose first middle) last = compose first (compose middle last) := by
  apply ext
  · exact Direction.multiply_assoc first.positive first.direction middle.direction last.direction
  · change first.winding + middle.winding + Direction.carry first.positive first.direction middle.direction +
      last.winding + Direction.carry first.positive
        (Direction.multiply first.positive first.direction middle.direction) last.direction =
      first.winding + (middle.winding + last.winding +
        Direction.carry first.positive middle.direction last.direction) +
      Direction.carry first.positive first.direction
        (Direction.multiply first.positive middle.direction last.direction)
    have cocycle := Direction.carry_cocycle first.positive first.direction middle.direction last.direction
    omega0

/-- Lifted composition is commutative with equality of both the direction and signed winding. -/
theorem compose_comm (left right : Lifted parameter) : compose left right = compose right left := by
  apply ext
  · exact Direction.multiply_comm left.positive left.direction right.direction
  · rewrite [compose_winding, compose_winding,
      Direction.carry_comm left.positive left.direction right.direction]
    omega0

/-- The included zero turn is a left identity in the original parameter. -/
theorem zero_compose (positive : 0 < parameter) (turn : Lifted parameter) :
    compose (zero positive) turn = turn := by
  apply ext
  · exact Direction.one_multiply positive turn.direction
  · change 0 + turn.winding + Direction.carry positive Direction.one turn.direction = turn.winding
    rewrite [Direction.carry_one_left]
    omega0

/-- The included zero turn is a right identity in the original parameter. -/
theorem compose_zero (positive : 0 < parameter) (turn : Lifted parameter) :
    compose turn (zero positive) = turn :=
  (compose_comm turn (zero positive)).trans (zero_compose positive turn)

/-- Reverse a turn with the conjugate direction and the signed winding needed at the original cut. -/
@[expose] def inverse (turn : Lifted parameter) : Lifted parameter :=
  ⟨turn.positive, turn.direction.conjugate,
    -turn.winding - Direction.branchCarry turn.direction Direction.one⟩

/-- Composition with signed reversal gives the zero turn, including the original branch endpoint. -/
theorem compose_inverse (turn : Lifted parameter) : compose turn turn.inverse = zero turn.positive := by
  apply ext
  · exact Direction.multiply_conjugate turn.positive turn.direction
  · change turn.winding + (-turn.winding - Direction.branchCarry turn.direction Direction.one) +
      Direction.carry turn.positive turn.direction turn.direction.conjugate = 0
    have crossing := Direction.carry_of_product turn.positive turn.direction turn.direction.conjugate
      Direction.one (Direction.multiply_conjugate turn.positive turn.direction).symm
    omega0

/-- Signed reversal also gives a left inverse for the retained lifted turn. -/
theorem inverse_compose (turn : Lifted parameter) : compose turn.inverse turn = zero turn.positive :=
  (compose_comm turn.inverse turn).trans (compose_inverse turn)

/-- Two lifted displacements through the same retained middle lift telescope exactly. -/
theorem displacement_compose (source middle target : Lifted parameter) :
    compose (compose source.inverse middle) (compose middle.inverse target) =
      compose source.inverse target := by
  rewrite [compose_assoc source.inverse middle (compose middle.inverse target),
    ← compose_assoc middle middle.inverse target, compose_inverse, zero_compose]
  rfl

/-- A common original left turn cancels from an equality of lifted compositions. -/
theorem compose_left_cancel (first left right : Lifted parameter)
    (same : compose first left = compose first right) : left = right := by
  have transported := congrArg (compose first.inverse) same
  rewrite [← compose_assoc, ← compose_assoc, inverse_compose, zero_compose, zero_compose] at transported
  exact transported

/-- A common original right turn cancels from an equality of lifted compositions. -/
theorem compose_right_cancel (left right last : Lifted parameter)
    (same : compose left last = compose right last) : left = right := by
  rewrite [compose_comm left last, compose_comm right last] at same
  exact compose_left_cancel last left right same

/-- Applying signed reversal twice restores both the original direction and winding. -/
theorem inverse_inverse (turn : Lifted parameter) : turn.inverse.inverse = turn := by
  apply compose_left_cancel turn.inverse
  exact (compose_inverse turn.inverse).trans (inverse_compose turn).symm

/-- Four original turns can be regrouped while preserving their signed winding and projected product. -/
theorem compose_interchange (first second third fourth : Lifted parameter) :
    compose (compose first second) (compose third fourth) =
      compose (compose first third) (compose second fourth) := by
  rewrite [compose_assoc first second (compose third fourth),
    ← compose_assoc second third fourth, compose_comm second third,
    compose_assoc third second fourth, ← compose_assoc first third (compose second fourth)]
  rfl

/-- Signed reversal distributes over composition of two original lifted turns. -/
theorem inverse_compose_eq (left right : Lifted parameter) :
    (compose left right).inverse = compose left.inverse right.inverse := by
  apply compose_left_cancel (compose left right)
  rewrite [compose_inverse, compose_interchange, compose_inverse, compose_inverse, zero_compose]
  rfl

/-- Reversing zero preserves the included initial ray and zero signed winding. -/
theorem inverse_zero (positive : 0 < parameter) : (zero positive).inverse = zero positive := by
  apply compose_left_cancel (zero positive)
  rewrite [compose_inverse, zero_compose]
  rfl

/-- Repeat the original lifted turn a finite natural number of times. -/
@[expose] def naturalMultiple (turn : Lifted parameter) : Nat → Lifted parameter
  | 0 => zero turn.positive
  | count + 1 => compose (naturalMultiple turn count) turn

/-- Zero repetitions give the included initial ray with zero winding. -/
theorem naturalMultiple_zero (turn : Lifted parameter) : naturalMultiple turn 0 = zero turn.positive := rfl

/-- One repetition retains the original lifted turn. -/
theorem naturalMultiple_one (turn : Lifted parameter) : naturalMultiple turn 1 = turn :=
  zero_compose turn.positive turn

/-- Natural repetition adds counts through exact lifted composition. -/
theorem naturalMultiple_add (turn : Lifted parameter) (first second : Nat) :
    naturalMultiple turn (first + second) = compose (naturalMultiple turn first) (naturalMultiple turn second) := by
  induction second with
  | zero => exact (compose_zero turn.positive (naturalMultiple turn first)).symm
  | succ second inductionHypothesis =>
      change compose (naturalMultiple turn (first + second)) turn =
        compose (naturalMultiple turn first) (compose (naturalMultiple turn second) turn)
      rewrite [inductionHypothesis]
      exact compose_assoc _ _ _

/-- Finite repetition distributes over the composition of the two retained turns. -/
theorem naturalMultiple_compose (left right : Lifted parameter) (count : Nat) :
    naturalMultiple (compose left right) count =
      compose (naturalMultiple left count) (naturalMultiple right count) := by
  induction count with
  | zero => exact (zero_compose left.positive (zero right.positive)).symm
  | succ count inductionHypothesis =>
      change compose (naturalMultiple (compose left right) count) (compose left right) =
        compose (compose (naturalMultiple left count) left) (compose (naturalMultiple right count) right)
      rewrite [inductionHypothesis]
      exact compose_interchange _ _ _ _

/-- Signed integer repetition uses finite positive composition and its retained signed reversal. -/
@[expose] def multiple (turn : Lifted parameter) : Int → Lifted parameter
  | .ofNat count => naturalMultiple turn count
  | .negSucc count => (naturalMultiple turn (count + 1)).inverse

/-- A nonnegative integer multiple is the same retained finite natural repetition. -/
theorem multiple_ofNat (turn : Lifted parameter) (count : Nat) :
    multiple turn (.ofNat count) = naturalMultiple turn count := rfl

/-- A negative integer multiple reverses the corresponding positive finite repetition. -/
theorem multiple_negSucc (turn : Lifted parameter) (count : Nat) :
    multiple turn (.negSucc count) = (naturalMultiple turn (count + 1)).inverse := rfl

/-- Negating a natural repetition count gives its retained signed reversal, also at count zero. -/
theorem multiple_neg_ofNat (turn : Lifted parameter) (count : Nat) :
    multiple turn (-Int.ofNat count) = (naturalMultiple turn count).inverse := by
  cases count with
  | zero => exact (inverse_zero turn.positive).symm
  | succ count => rfl

/-- Negating any signed repetition count reverses the actual retained lifted multiple. -/
theorem multiple_neg (turn : Lifted parameter) (count : Int) :
    multiple turn (-count) = (multiple turn count).inverse := by
  cases count with
  | ofNat count => exact multiple_neg_ofNat turn count
  | negSucc count => exact (inverse_inverse (naturalMultiple turn (count + 1))).symm

/-- Subtracting finite repetition counts composes the first repetition with the reversal of the second. -/
private theorem multiple_sub_naturals (turn : Lifted parameter) (first second : Nat) :
    multiple turn (Int.ofNat first - Int.ofNat second) =
      compose (naturalMultiple turn first) (naturalMultiple turn second).inverse := by
  by_cases ordered : second ≤ first
  · let difference := first - second
    have sum : difference + second = first := by omega0
    have integerDifference : Int.ofNat first - Int.ofNat second = Int.ofNat difference := by
      rewrite [Int.ofNat_eq_natCast first, Int.ofNat_eq_natCast second, Int.ofNat_eq_natCast difference]
      omega0
    rewrite [integerDifference]
    have decomposition := naturalMultiple_add turn difference second
    rewrite [sum] at decomposition
    change naturalMultiple turn difference =
      compose (naturalMultiple turn first) (naturalMultiple turn second).inverse
    rewrite [decomposition, compose_assoc, compose_inverse, compose_zero]
    rfl
  · let difference := second - first
    have sum : first + difference = second := by omega0
    have integerDifference : Int.ofNat first - Int.ofNat second = -Int.ofNat difference := by
      rewrite [Int.ofNat_eq_natCast first, Int.ofNat_eq_natCast second, Int.ofNat_eq_natCast difference]
      omega0
    rewrite [integerDifference, multiple_neg_ofNat]
    have decomposition := naturalMultiple_add turn first difference
    rewrite [sum] at decomposition
    rewrite [decomposition, inverse_compose_eq, ← compose_assoc, compose_inverse, zero_compose]
    rfl

/-- Signed repetition adds integer counts through the same exact lifted composition. -/
theorem multiple_add (turn : Lifted parameter) (first second : Int) :
    multiple turn (first + second) = compose (multiple turn first) (multiple turn second) := by
  cases first with
  | ofNat first =>
      cases second with
      | ofNat second => exact naturalMultiple_add turn first second
      | negSucc second => exact multiple_sub_naturals turn first (second + 1)
  | negSucc first =>
      cases second with
      | ofNat second =>
          have sum : Int.negSucc first + Int.ofNat second = Int.ofNat second - Int.ofNat (first + 1) := by
            rewrite [Int.ofNat_eq_natCast (first + 1)]
            omega0
          rewrite [sum, multiple_sub_naturals, compose_comm]
          rfl
      | negSucc second =>
          have sum : Int.negSucc first + Int.negSucc second = -Int.ofNat ((first + 1) + (second + 1)) := by
            rewrite [Int.ofNat_eq_natCast ((first + 1) + (second + 1))]
            omega0
          rewrite [sum, multiple_neg_ofNat, naturalMultiple_add, inverse_compose_eq]
          rfl

/-- Signed integer repetition distributes over composition of the original turns. -/
theorem multiple_compose (left right : Lifted parameter) (count : Int) :
    multiple (compose left right) count = compose (multiple left count) (multiple right count) := by
  cases count with
  | ofNat count => exact naturalMultiple_compose left right count
  | negSucc count =>
      change (naturalMultiple (compose left right) (count + 1)).inverse =
        compose (naturalMultiple left (count + 1)).inverse (naturalMultiple right (count + 1)).inverse
      rewrite [naturalMultiple_compose]
      exact inverse_compose_eq _ _

/-- Signed complete turns compose by ordinary integer addition in the original parameter. -/
theorem integerTurns_compose (positive : 0 < parameter) (left right : Int) :
    compose (integerTurns positive left) (integerTurns positive right) = integerTurns positive (left + right) := by
  apply ext
  · exact Direction.one_multiply positive Direction.one
  · change left + right + Direction.carry positive Direction.one Direction.one = left + right
    rewrite [Direction.carry_one_left]
    omega0

/-- Two canonical positive half turns compose to one full turn, retaining the integer crossing. -/
theorem halfTurn_compose (positive : 0 < parameter) :
    compose (halfTurn positive) (halfTurn positive) = fullTurn positive := by
  apply ext
  · exact Direction.opposite_one_multiply positive
  · change 0 + 0 + Direction.carry positive Direction.one.opposite Direction.one.opposite = 1
    rewrite [Direction.carry_halfTurns]
    rfl

/-- A nonzero signed complete turn differs from zero even though their projections coincide. -/
theorem integerTurns_ne_zero (positive : 0 < parameter) (winding : Int) (nonzero : winding ≠ 0) :
    integerTurns positive winding ≠ zero positive := fun same => nonzero (congrArg Lifted.winding same)

/-- The positive full turn remains distinct from the zero turn in the retained integer lift. -/
theorem fullTurn_ne_zero (positive : 0 < parameter) : fullTurn positive ≠ zero positive :=
  integerTurns_ne_zero positive 1 (by decide)

/-- Reversing actual complete integer turns negates their retained signed count. -/
theorem inverse_integerTurns (positive : 0 < parameter) (count : Int) :
    (integerTurns positive count).inverse = integerTurns positive (-count) := by
  apply compose_left_cancel (integerTurns positive count)
  rewrite [compose_inverse, integerTurns_compose]
  have cancelled : count + -count = 0 := by omega0
  rewrite [cancelled]
  rfl

/-- Actual natural copies of one full turn retain the original natural count as their signed winding. -/
private theorem naturalMultiple_fullTurn (positive : 0 < parameter) : ∀ count : Nat,
    naturalMultiple (fullTurn positive) count = integerTurns positive (Int.ofNat count)
  | 0 => rfl
  | count + 1 => by
      change compose (naturalMultiple (fullTurn positive) count) (integerTurns positive 1) = _
      rewrite [naturalMultiple_fullTurn positive count, integerTurns_compose]
      apply congrArg (integerTurns positive)
      rewrite [Int.ofNat_eq_natCast count, Int.ofNat_eq_natCast (count + 1)]
      omega0

/-- Signed copies of the actual full turn are exactly the same retained integer turns.

Both direction and winding agree. Positive and negative cases use the
original finite repetition and signed reversal operations; no periodic
projection or exponential identity supplies the integer.
-/
theorem multiple_fullTurn (positive : 0 < parameter) (count : Int) :
    multiple (fullTurn positive) count = integerTurns positive count := by
  cases count with
  | ofNat count => exact naturalMultiple_fullTurn positive count
  | negSucc count =>
      change (naturalMultiple (fullTurn positive) (count + 1)).inverse = _
      rewrite [naturalMultiple_fullTurn, inverse_integerTurns]
      apply congrArg (integerTurns positive)
      rewrite [Int.ofNat_eq_natCast (count + 1)]
      omega0

/-- Two complete connector inventories determine the same physical turn against its raw and outer turns.

The identities retain their original signed windings, including full
turns in the connector terms. Associativity and the actual inverse final
connector eliminate those terms; projected endpoint agreement alone
would not imply the conclusion.
-/
theorem connector_balance (initial physical final raw outer : Lifted parameter)
    (localBalance : compose initial (compose physical final) = raw)
    (outerBalance : compose initial outer = final.inverse) :
    physical = compose raw outer := by
  apply Eq.symm
  calc
    compose raw outer = compose (compose initial (compose physical final)) outer :=
      congrArg (fun turn => compose turn outer) localBalance.symm
    _ = compose (compose initial outer) (compose physical final) :=
      (compose_assoc _ _ _).trans
        ((congrArg (compose initial) (compose_comm (compose physical final) outer)).trans
          (compose_assoc _ _ _).symm)
    _ = compose (compose physical final) final.inverse :=
      (compose_comm _ _).trans (congrArg (compose (compose physical final)) outerBalance)
    _ = physical := (compose_assoc _ _ _).trans
      ((congrArg (compose physical) (compose_inverse final)).trans
        (compose_zero physical.positive physical))

end Lifted

end Purelib.Geometry.Rational.Plane.Turn
