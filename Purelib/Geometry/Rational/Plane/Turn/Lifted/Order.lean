module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Tactic.QuotientFreeOmega

/-!
# Order on exact lifted turns

Signed winding is compared first, then the actual normalized direction at the
half-open positive-real cut. The computed carry transports this order through
composition, including the case where adjacent integer windings become equal
after different branch crossings.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational}

/-- Strict turn order compares the signed winding and then the retained direction at the original cut. -/
@[expose] def Before (left right : Lifted parameter) : Prop :=
  left.winding < right.winding ∨
    (left.winding = right.winding ∧ Direction.Before left.direction right.direction)

/-- Strict lifted order is decidable from the signed integers and original rational coordinates. -/
instance beforeDecidable (left right : Lifted parameter) : Decidable (Before left right) :=
  inferInstanceAs (Decidable (left.winding < right.winding ∨
    (left.winding = right.winding ∧ Direction.Before left.direction right.direction)))

/-- A lifted turn does not strictly precede itself. -/
theorem before_irrefl (turn : Lifted parameter) : ¬ Before turn turn := by
  intro before
  rcases before with winding | ⟨_, direction⟩
  · omega0
  · exact Direction.before_irrefl turn.direction direction

/-- Strict lifted order is transitive, preserving the actual signed winding. -/
theorem before_trans (first middle last : Lifted parameter)
    (firstMiddle : Before first middle) (middleLast : Before middle last) : Before first last := by
  rcases firstMiddle with firstLess | ⟨firstSame, firstDirection⟩
  · rcases middleLast with lastLess | ⟨lastSame, _⟩
    · exact .inl (by omega0)
    · exact .inl (by omega0)
  · rcases middleLast with lastLess | ⟨lastSame, lastDirection⟩
    · exact .inl (by omega0)
    · exact .inr ⟨firstSame.trans lastSame,
        Direction.before_trans _ _ _ firstDirection lastDirection⟩

/-- A strict lifted comparison excludes its reverse. -/
theorem before_asymm (left right : Lifted parameter) (ordered : Before left right) : ¬ Before right left :=
  fun reverse => before_irrefl left (before_trans left right left ordered reverse)

/-- Two retained lifted turns are strictly ordered in one direction or equal in both data fields. -/
theorem before_trichotomy (left right : Lifted parameter) :
    Before left right ∨ left = right ∨ Before right left := by
  by_cases forward : left.winding < right.winding
  · exact .inl (.inl forward)
  · by_cases reverse : right.winding < left.winding
    · exact .inr (.inr (.inl reverse))
    · have winding : left.winding = right.winding := by omega0
      rcases Direction.before_trichotomy left.direction right.direction with first | same | last
      · exact .inl (.inr ⟨winding, first⟩)
      · exact .inr (.inl (ext same winding))
      · exact .inr (.inr (.inr ⟨winding.symm, last⟩))

/-- Composition on the left preserves strict lifted order with its actual branch carries. -/
theorem before_compose_left (base left right : Lifted parameter) (ordered : Before left right) :
    Before (compose base left) (compose base right) := by
  change base.winding + left.winding + Direction.carry base.positive base.direction left.direction <
      base.winding + right.winding + Direction.carry base.positive base.direction right.direction ∨
    (base.winding + left.winding + Direction.carry base.positive base.direction left.direction =
        base.winding + right.winding + Direction.carry base.positive base.direction right.direction ∧
      Direction.Before (Direction.multiply base.positive base.direction left.direction)
        (Direction.multiply base.positive base.direction right.direction))
  rcases ordered with winding | ⟨same, directions⟩
  · have leftBounds := Direction.carry_bounds base.positive base.direction left.direction
    have rightBounds := Direction.carry_bounds base.positive base.direction right.direction
    have leftNonnegative := leftBounds.1
    have leftUpper := leftBounds.2
    have rightNonnegative := rightBounds.1
    have rightUpper := rightBounds.2
    clear leftBounds rightBounds
    by_cases stillLess :
        base.winding + left.winding + Direction.carry base.positive base.direction left.direction <
          base.winding + right.winding + Direction.carry base.positive base.direction right.direction
    · exact .inl stillLess
    · have equal :
          base.winding + left.winding + Direction.carry base.positive base.direction left.direction =
            base.winding + right.winding + Direction.carry base.positive base.direction right.direction := by omega0
      have leftCount : Direction.carry base.positive base.direction left.direction = 1 := by omega0
      have rightCount : Direction.carry base.positive base.direction right.direction = 0 := by omega0
      have crossing := (Direction.branchCarry_eq_one_iff base.direction
        (Direction.multiply base.positive base.direction left.direction)).mp leftCount
      have noCrossing := (Direction.branchCarry_eq_zero_iff base.direction
        (Direction.multiply base.positive base.direction right.direction)).mp rightCount
      refine .inr ⟨equal, ?_⟩
      rcases Direction.before_trichotomy base.direction
          (Direction.multiply base.positive base.direction right.direction) with forward | endpoint | reverse
      · exact Direction.before_trans _ _ _ crossing forward
      · exact endpoint ▸ crossing
      · exact False.elim (noCrossing reverse)
  · rcases Direction.carry_before base.positive base.direction left.direction right.direction directions with
        counts | ⟨equal, products⟩
    · exact .inl (by omega0)
    · exact .inr ⟨by omega0, products⟩

/-- A common composed left turn can be cancelled from a strict comparison. -/
theorem before_compose_left_iff (base left right : Lifted parameter) :
    Before (compose base left) (compose base right) ↔ Before left right := by
  constructor
  · intro ordered
    have transported := before_compose_left base.inverse (compose base left) (compose base right) ordered
    rewrite [← compose_assoc, ← compose_assoc, inverse_compose, zero_compose, zero_compose] at transported
    exact transported
  · exact before_compose_left base left right

/-- A common composed right turn can be cancelled from a strict comparison. -/
theorem before_compose_right_iff (left right base : Lifted parameter) :
    Before (compose left base) (compose right base) ↔ Before left right := by
  rewrite [compose_comm left base, compose_comm right base]
  exact before_compose_left_iff base left right

/-- A weak lifted comparison excludes the strict reverse comparison. -/
@[expose] def AtMost (left right : Lifted parameter) : Prop := ¬ Before right left

/-- Weak lifted order is decided by the same finite integer and rational comparisons. -/
instance atMostDecidable (left right : Lifted parameter) : Decidable (AtMost left right) :=
  inferInstanceAs (Decidable (¬ Before right left))

/-- Weak lifted order is exactly strict order or equality of the original lifted data. -/
theorem atMost_iff_before_or_eq (left right : Lifted parameter) :
    AtMost left right ↔ Before left right ∨ left = right := by
  constructor
  · intro weak
    rcases before_trichotomy left right with forward | same | reverse
    · exact .inl forward
    · exact .inr same
    · exact False.elim (weak reverse)
  · intro ordered
    rcases ordered with forward | same
    · exact before_asymm left right forward
    · cases same
      exact before_irrefl left

/-- Every retained turn weakly precedes itself. -/
theorem atMost_refl (turn : Lifted parameter) : AtMost turn turn := before_irrefl turn

/-- Weak lifted order is antisymmetric on the actual direction and signed winding. -/
theorem atMost_antisymm (left right : Lifted parameter)
    (forward : AtMost left right) (reverse : AtMost right left) : left = right := by
  rcases (atMost_iff_before_or_eq left right).mp forward with ordered | same
  · exact False.elim (reverse ordered)
  · exact same

/-- Weak lifted order is transitive. -/
theorem atMost_trans (first middle last : Lifted parameter)
    (firstMiddle : AtMost first middle) (middleLast : AtMost middle last) : AtMost first last := by
  rcases (atMost_iff_before_or_eq first middle).mp firstMiddle with first | first
  · rcases (atMost_iff_before_or_eq middle last).mp middleLast with second | second
    · exact (atMost_iff_before_or_eq _ _).mpr (.inl (before_trans _ _ _ first second))
    · exact second ▸ firstMiddle
  · exact first.symm ▸ middleLast

/-- Weak comparisons cancel a common original composed left turn. -/
theorem atMost_compose_left_iff (base left right : Lifted parameter) :
    AtMost (compose base left) (compose base right) ↔ AtMost left right := by
  constructor
  · intro weak reverse
    exact weak ((before_compose_left_iff base right left).mpr reverse)
  · intro weak reverse
    exact weak ((before_compose_left_iff base right left).mp reverse)

end Purelib.Geometry.Rational.Plane.Turn.Lifted
