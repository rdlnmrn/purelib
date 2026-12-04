module

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Independently realized directed angular arcs

A supplied normalized direction determines a finite ordered list of
admitted positive angular steps. The original coordinate realization owns
their actual segment comparisons; its independent scanner supplies the
retained displacement. The same steps realize that displacement at every
supplied initial ray.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization

open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {parameter : Rational}

namespace Arc

/-- A direction on the original real axis is its actual positive or negative normalized unit ray. -/
private theorem axis_negative (phase : Direction parameter) (imaginaryZero : phase.value.im = 0)
    (different : phase ≠ Direction.one) : phase = Direction.one.opposite := by
  have unit := phase.normalized
  change Fraction.abs phase.value.re + Fraction.abs phase.value.im = 1 at unit
  rewrite [imaginaryZero, Bounds.Abs.abs_of_nonnegative (Basic.le_refl 0)] at unit
  have scalar : Fraction.abs phase.value.re = 1 := (by ring1 :
    Fraction.abs phase.value.re = Fraction.abs phase.value.re + 0).trans unit
  rcases lt_trichotomy phase.value.re 0 with negative | zero | positive
  · have real := (Bounds.Abs.abs_of_nonpositive negative.le).symm.trans scalar
    have coefficient : phase.value.re = -1 := by
      have negated := congrArg (fun value : Rational => -value) real
      exact (by ring1 : -(-phase.value.re) = phase.value.re).symm.trans negated
    apply Direction.ext
    exact Pair.ext coefficient imaginaryZero
  · rewrite [zero, Bounds.Abs.abs_of_nonnegative (Basic.le_refl 0)] at scalar
    exact False.elim ((by decide : (0 : Rational) ≠ 1) scalar)
  · have coefficient := (Bounds.Abs.abs_of_nonnegative positive.le).symm.trans scalar
    have same : phase = Direction.one := by
      apply Direction.ext
      exact Pair.ext coefficient imaginaryZero
    exact False.elim (different same)

/-- Every original normalized phase receives deterministic empty, upper, half or lower positive angular steps. -/
@[expose] def steps (positive : 0 < parameter) (phase : Direction parameter) : List (Lifted parameter) :=
  let quarter := Lifted.positiveTurn positive (Direction.imaginary : Direction parameter)
  if phase = Direction.one then []
  else if 0 < phase.value.im then [Lifted.positiveTurn positive phase]
  else if phase.value.im < 0 then [quarter, quarter, Lifted.positiveTurn positive phase.opposite]
  else [quarter, quarter]

/-- Each selected original angular step has zero winding and strictly positive imaginary direction. -/
theorem steps_admitted (positive : 0 < parameter) (phase : Direction parameter)
    (entry : Lifted parameter) (member : entry ∈ steps positive phase) :
    entry.winding = 0 ∧ 0 < entry.direction.value.im := by
  dsimp only [steps] at member
  by_cases origin : phase = Direction.one
  · rewrite [ite_eq_left origin] at member
    nomatch member
  · rewrite [ite_eq_right origin] at member
    by_cases upper : 0 < phase.value.im
    · rewrite [ite_eq_left upper] at member
      cases member with
      | head => exact ⟨rfl, upper⟩
      | tail _ impossible => nomatch impossible
    · rewrite [ite_eq_right upper] at member
      by_cases lower : phase.value.im < 0
      · rewrite [ite_eq_left lower] at member
        cases member with
        | head => exact ⟨rfl, by change (0 : Rational) < 1; decide⟩
        | tail _ rest =>
          cases rest with
          | head => exact ⟨rfl, by change (0 : Rational) < 1; decide⟩
          | tail _ rest =>
            cases rest with
            | head =>
              constructor
              · rfl
              · have positiveImaginary := Arithmetic.neg_lt_neg_direct lower
                change 0 < -phase.value.im
                exact positiveImaginary
            | tail _ impossible => nomatch impossible
      · rewrite [ite_eq_right lower] at member
        cases member with
        | head => exact ⟨rfl, by change (0 : Rational) < 1; decide⟩
        | tail _ rest =>
          cases rest with
          | head => exact ⟨rfl, by change (0 : Rational) < 1; decide⟩
          | tail _ impossible => nomatch impossible

/-- The actual selected angular steps project to their same original requested normalized direction. -/
theorem steps_phase (positive : 0 < parameter) (phase : Direction parameter) :
    (Lifted.sum positive id (steps positive phase)).direction = phase := by
  dsimp only [steps]
  by_cases origin : phase = Direction.one
  · rewrite [ite_eq_left origin]
    exact origin.symm
  · rewrite [ite_eq_right origin]
    by_cases upper : 0 < phase.value.im
    · rewrite [ite_eq_left upper]
      exact congrArg Lifted.direction (Lifted.sum_singleton positive id (Lifted.positiveTurn positive phase))
    · rewrite [ite_eq_right upper]
      by_cases lower : phase.value.im < 0
      · rewrite [ite_eq_left lower]
        change Direction.multiply positive Direction.imaginary
          (Direction.multiply positive Direction.imaginary
            (Direction.multiply positive phase.opposite Direction.one)) = phase
        rewrite [Direction.multiply_one, ← Direction.multiply_assoc, Direction.imaginary_multiply,
          Direction.multiply_opposite_left, Direction.one_multiply, Direction.opposite_opposite]
        rfl
      · rewrite [ite_eq_right lower]
        have imaginaryZero := Basic.le_antisymm phase.value.im 0 (Arithmetic.le_of_not_gt_direct upper)
          (Arithmetic.le_of_not_gt_direct lower)
        have antipodal := axis_negative phase imaginaryZero origin
        change Direction.multiply positive Direction.imaginary
          (Direction.multiply positive Direction.imaginary Direction.one) = phase
        rewrite [Direction.multiply_one, Direction.imaginary_multiply]
        exact antipodal.symm

/-- Two original positive quarter steps reach the canonical half turn without a full-period carry. -/
private theorem quarters_turn (positive : 0 < parameter) :
    Lifted.compose (Lifted.positiveTurn positive (Direction.imaginary : Direction parameter))
      (Lifted.positiveTurn positive Direction.imaginary) = Lifted.halfTurn positive := by
  apply Lifted.ext
  · exact Direction.imaginary_multiply positive
  · change 0 + 0 + Direction.carry positive Direction.imaginary Direction.imaginary = 0
    have count : Direction.carry positive (Direction.imaginary : Direction parameter) Direction.imaginary = 0 := by
      change Direction.branchCarry Direction.imaginary (Direction.multiply positive Direction.imaginary
        Direction.imaginary) = 0
      rewrite [Direction.imaginary_multiply]
      apply Direction.branchCarry_of_not_before
      intro crossing
      rcases crossing with first | second
      · exact Direction.not_upper_opposite_one first.1
      · exact Direction.not_upper_opposite_one
          (second.1.mpr (.inl (by change (0 : Rational) < 1; decide)))
    rewrite [count]
    rfl

/-- The deterministic original phase steps give the canonical positive turn with zero extra winding.

The actual empty, upper, antipodal and lower selections retain every
positive step occurrence. The lower case uses its genuine imaginary sign
to exclude a further positive-cut carry; endpoint agreement alone is not
the proof of the signed lift.
-/
theorem steps_turn (positive : 0 < parameter) (phase : Direction parameter) :
    Lifted.sum positive id (steps positive phase) = Lifted.positiveTurn positive phase := by
  dsimp only [steps]
  by_cases origin : phase = Direction.one
  · rewrite [ite_eq_left origin, origin]
    rfl
  · rewrite [ite_eq_right origin]
    by_cases upper : 0 < phase.value.im
    · rewrite [ite_eq_left upper]
      exact Lifted.sum_singleton positive id _
    · rewrite [ite_eq_right upper]
      by_cases lower : phase.value.im < 0
      · rewrite [ite_eq_left lower]
        change Lifted.compose (Lifted.positiveTurn positive Direction.imaginary)
          (Lifted.compose (Lifted.positiveTurn positive Direction.imaginary)
            (Lifted.compose (Lifted.positiveTurn positive phase.opposite) (Lifted.zero positive))) = _
        rewrite [Lifted.compose_zero, ← Lifted.compose_assoc, quarters_turn]
        have product : Direction.multiply positive Direction.one.opposite phase.opposite = phase := by
          rewrite [Direction.multiply_opposite_left, Direction.one_multiply, Direction.opposite_opposite]
          rfl
        have noCrossing : ¬ Direction.Before phase Direction.one.opposite := by
          intro crossing
          rcases crossing with first | second
          · exact lower.not_ge (Direction.im_nonneg_of_upper phase first.1)
          · have scalar : Direction.cross phase Direction.one.opposite = phase.value.im := by
              change phase.value.re * 0 - phase.value.im * (-1) = phase.value.im
              ring1
            rewrite [scalar] at second
            exact lower.not_ge second.2.le
        apply Lifted.ext
        · exact product
        · change 0 + 0 + Direction.carry positive Direction.one.opposite phase.opposite = 0
          change 0 + 0 + Direction.branchCarry Direction.one.opposite
            (Direction.multiply positive Direction.one.opposite phase.opposite) = 0
          rewrite [product, Direction.branchCarry_of_not_before _ _ noCrossing]
          rfl
      · rewrite [ite_eq_right lower]
        have imaginaryZero := Basic.le_antisymm phase.value.im 0 (Arithmetic.le_of_not_gt_direct upper)
          (Arithmetic.le_of_not_gt_direct lower)
        have antipodal := axis_negative phase imaginaryZero origin
        change Lifted.compose (Lifted.positiveTurn positive Direction.imaginary)
          (Lifted.compose (Lifted.positiveTurn positive Direction.imaginary) (Lifted.zero positive)) = _
        rewrite [Lifted.compose_zero, quarters_turn, antipodal]
        rfl

end Arc

set_option genInjectivity false in
/-- A directed arc retains its selected finite steps and their actual independently compared original coordinate path.

Realization owns positive segment comparisons for a supplied entry list.
This certificate additionally owns deterministic step selection for the same
requested phase, its exact projected endpoint and a once-read displacement
from that original scanner. No winding or desired displacement is assumed.
-/
structure Arc (positive : 0 < parameter) (phase : Direction parameter) where
  /-- The actual retained finite angular step list. -/
  entries : List (Lifted parameter)
  /-- Every retained step has its original direct positive-segment admission evidence. -/
  admitted : ∀ entry ∈ entries, entry.winding = 0 ∧ 0 < entry.direction.value.im
  /-- The complete original independently compared coordinate realization, retained unchanged. -/
  original : Realization positive id Direction.one entries
  /-- The actual original coordinate endpoint is the same requested phase. -/
  endpoint_eq : original.terminal = phase
  /-- The materialized signed displacement read from the same original scanner. -/
  displacement : Lifted parameter
  /-- The displacement adopts that same complete original independently compared traversal. -/
  displacement_eq : displacement = original.chain.turn

constructive_injectivity Arc

namespace Arc

/-- Select and independently realize the actual finite directed arc once for the supplied normalized phase. -/
@[expose] def ofDirection (positive : 0 < parameter) (phase : Direction parameter) : Arc positive phase :=
  let entries := steps positive phase
  let admitted := steps_admitted positive phase
  let original := Realization.ofTurns positive id Direction.one entries admitted
  let displacement := original.chain.turn
  { entries := entries
    admitted := admitted
    original := original
    endpoint_eq := original.terminal_eq.trans
      ((Direction.one_multiply positive _).trans (steps_phase positive phase))
    displacement := displacement
    displacement_eq := rfl }

/-- Independently realize the same retained original arc steps at a supplied actual initial ray. -/
@[expose] def realize {positive : 0 < parameter} {phase : Direction parameter} (arc : Arc positive phase)
    (base : Direction parameter) : Realization positive id base arc.entries :=
  Realization.ofTurns positive id base arc.entries arc.admitted

/-- Every shifted arc adopts the same original scanned displacement through its unchanged step list. -/
theorem realize_turn {positive : 0 < parameter} {phase : Direction parameter} (arc : Arc positive phase)
    (base : Direction parameter) : (arc.realize base).chain.turn = arc.displacement :=
  (arc.realize base).chain_turn.trans (arc.original.chain_turn.symm.trans arc.displacement_eq.symm)

/-- Every shifted original arc ends at the same projected phase applied to its supplied initial ray. -/
theorem realize_terminal {positive : 0 < parameter} {phase : Direction parameter} (arc : Arc positive phase)
    (base : Direction parameter) : (arc.realize base).terminal = Direction.multiply positive base phase := by
  have original := (arc.original.terminal_eq.trans (Direction.one_multiply positive _)).symm.trans arc.endpoint_eq
  exact (arc.realize base).terminal_eq.trans (congrArg (Direction.multiply positive base) original)

/-- The shifted scanner transports the actual initial branch with its independently computed crossing count. -/
theorem realize_branch {positive : 0 < parameter} {phase : Direction parameter} (arc : Arc positive phase)
    (base : Direction parameter) :
    Lifted.compose (Lifted.positiveTurn positive base) arc.displacement =
      Lifted.compose (Lifted.positiveTurn positive (Direction.multiply positive base phase))
        (Lifted.integerTurns positive (arc.realize base).chain.crossings) := by
  have branch := (arc.realize base).chain.initial_compose_turn
  rewrite [(arc.realize base).chain_initial, (arc.realize base).chain_terminal,
    arc.realize_terminal base, arc.realize_turn base] at branch
  exact branch

/-- The actual shifted coordinate word retains both endpoint quarter phases and its original scanner cuts. -/
theorem realize_raw {positive : 0 < parameter} {phase : Direction parameter} (arc : Arc positive phase)
    (base : Direction parameter) :
    Basic.chainRaw coordinatePolynomial (point base) (arc.realize base).points =
      vertexQuarterPhase coordinatePolynomial (point (Direction.multiply positive base phase)) -
        vertexQuarterPhase coordinatePolynomial (point base) + 4 * (arc.realize base).chain.crossings := by
  have endpoint := (arc.realize base).terminal_point.trans (congrArg point (arc.realize_terminal base))
  exact (arc.realize base).chain.raw_eq.trans (congrArg (fun reading : Int =>
    reading - vertexQuarterPhase coordinatePolynomial (point base) + 4 * (arc.realize base).chain.crossings)
    (congrArg (vertexQuarterPhase coordinatePolynomial) endpoint))

/-- The computing arc's actual independent scanner realizes the canonical positive lift of its same original phase. -/
theorem ofDirection_displacement (positive : 0 < parameter) (phase : Direction parameter) :
    (ofDirection positive phase).displacement = Lifted.positiveTurn positive phase :=
  (ofDirection positive phase).displacement_eq.trans
    ((ofDirection positive phase).original.chain_turn.trans (steps_turn positive phase))

/-- The same deterministic original arc retains its independently scanned displacement at every supplied base ray. -/
theorem ofDirection_realize_turn (positive : 0 < parameter) (phase base : Direction parameter) :
    ((ofDirection positive phase).realize base).chain.turn = Lifted.positiveTurn positive phase :=
  ((ofDirection positive phase).realize_turn base).trans (ofDirection_displacement positive phase)

/-- The shifted computing arc's original independent scanner derives the actual product carry at the retained base.

The whole original realized coordinate path and all step comparisons are
unchanged. Its retained scanner branch identity and genuinely determined
canonical displacement derive the count, including empty and axis arcs.
-/
theorem ofDirection_realize_crossings (positive : 0 < parameter) (phase base : Direction parameter) :
    ((ofDirection positive phase).realize base).chain.crossings = Direction.carry positive base phase := by
  have branch := congrArg Lifted.winding ((ofDirection positive phase).realize_branch base)
  rewrite [ofDirection_displacement] at branch
  change 0 + 0 + Direction.carry positive base phase =
    0 + ((ofDirection positive phase).realize base).chain.crossings +
      Direction.carry positive (Direction.multiply positive base phase) Direction.one at branch
  rewrite [Direction.carry_one_right] at branch
  exact ((by ring1 : Direction.carry positive base phase = 0 + 0 + Direction.carry positive base phase).trans
    (branch.trans (by ring1))).symm

end Arc

end Purelib.Geometry.Rational.Polygon.Turning.Realization
