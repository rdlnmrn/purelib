module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Reversed original-path traversals

The descending traversal retains its original forward comparison unchanged.
Its initial and terminal directions read the existing endpoint caches in
reverse order. Its signed crossing correction and lifted displacement are
the exact negatives of those of the retained whole original path.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)

set_option genInjectivity false in
/-- A descending original polynomial edge retaining the exact forward comparison of its reversed owner. -/
structure Reversal (edge : PolynomialEdge) (parameter : Rational) where
  /-- The whole original path certificates and normalization caches are retained in their original forward owner. -/
  original : Comparison edge.reverse parameter

constructive_injectivity Reversal

namespace Reversal

/-- Reverse an actual compared edge by retaining its complete original comparison through the owner involution. -/
@[expose] def ofComparison {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    Reversal edge.reverse parameter :=
  ⟨edge.reverse_reverse.symm ▸ comparison⟩

/-- Construct a descending original-path comparison from positive whole-path clearance.

The original parameter interval is retained in increasing order for its
strict whole-cell certificates. The actual edge keeps its decreasing source
and target, and its reversed forward comparison is constructed only once.
-/
@[expose] def ofClearance (edge : PolynomialEdge) (positive : 0 < parameter)
    (proper : edge.stop < edge.start)
    (clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.stop, edge.start, proper.le⟩) : Reversal edge parameter :=
  ⟨Comparison.ofClearance edge.reverse positive proper clearance⟩

/-- Read the positive original turning parameter from the same retained comparison. -/
theorem positive {edge : PolynomialEdge} (reversal : Reversal edge parameter) : 0 < parameter :=
  reversal.original.traversal.positive

/-- The descending path starts with the exact original forward terminal direction cache. -/
@[expose] def initial {edge : PolynomialEdge} (reversal : Reversal edge parameter) : Direction parameter :=
  reversal.original.traversal.terminal.direction

/-- The descending path terminates with the exact original forward initial direction cache. -/
@[expose] def terminal {edge : PolynomialEdge} (reversal : Reversal edge parameter) : Direction parameter :=
  reversal.original.traversal.initial.direction

/-- Reverse the independently computed geometric crossing count without reading any raw index. -/
@[expose] def crossings {edge : PolynomialEdge} (reversal : Reversal edge parameter) : Int :=
  -reversal.original.traversal.crossings

/-- Reversing a retained comparison negates that same independently computed crossing count.

The original comparison is kept through its exact double-reversal owner
transport. Its cached traversal and endpoint normalizations are read by the
original cast law; no scan or raw winding is recomputed.
-/
theorem ofComparison_crossings {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    (ofComparison comparison).crossings = -comparison.traversal.crossings := by
  change -(comparison.cast edge.reverse_reverse.symm).traversal.crossings = _
  rewrite [comparison.cast_crossings edge.reverse_reverse.symm]
  rfl

/-- Read the actual signed lifted reversal of the retained whole original path displacement. -/
@[expose] def turn {edge : PolynomialEdge} (reversal : Reversal edge parameter) : Lifted parameter :=
  reversal.original.traversal.turn.inverse

/-- The original reversal adopter reads the exact inverse turn of its supplied whole comparison. -/
theorem ofComparison_turn {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    (ofComparison comparison).turn = comparison.traversal.turn.inverse := by
  cases edge
  rfl

/-- The actual descending source retains the exact original terminal normalization factor and direction cache. -/
theorem source_readback {edge : PolynomialEdge} (reversal : Reversal edge parameter) :
    value edge parameter edge.start =
      Pair.scale reversal.original.traversal.terminal.length reversal.initial.value := by
  calc
    _ = value edge parameter reversal.original.interval.upper :=
      congrArg (value edge parameter) reversal.original.stop_eq.symm
    _ = _ := reversal.original.traversal.terminal.source_eq

/-- The actual descending target retains the exact original initial normalization factor and direction cache. -/
theorem target_readback {edge : PolynomialEdge} (reversal : Reversal edge parameter) :
    value edge parameter edge.stop = Pair.scale reversal.original.traversal.initial.length reversal.terminal.value := by
  calc
    _ = value edge parameter reversal.original.interval.lower :=
      congrArg (value edge parameter) reversal.original.start_eq.symm
    _ = _ := reversal.original.traversal.initial.source_eq

/-- Every parameter between the descending original endpoints remains certified nonzero by the same whole path. -/
theorem eval_ne_zero {edge : PolynomialEdge} (reversal : Reversal edge parameter) {time : Rational}
    (inside : edge.stop ≤ time ∧ time ≤ edge.start) :
    edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0 := reversal.original.eval_ne_zero inside

/-- The original descending raw reading retains its reversed endpoint correction and signed geometric crossings. -/
theorem raw_eq {edge : PolynomialEdge} (reversal : Reversal edge parameter) :
    edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start + 4 * reversal.crossings := by
  have raw := reversal.original.reverse_raw_eq
  rewrite [edge.reverse_reverse] at raw
  exact raw

/-- The actual lifted descending path exactly cancels its retained original forward displacement. -/
theorem original_compose_turn {edge : PolynomialEdge} (reversal : Reversal edge parameter) :
    Lifted.compose reversal.original.traversal.turn reversal.turn = Lifted.zero reversal.positive :=
  Lifted.compose_inverse reversal.original.traversal.turn

/-- The reversed canonical source lift reaches the retained original initial ray with the negative cut correction. -/
theorem initial_compose_turn {edge : PolynomialEdge} (reversal : Reversal edge parameter) :
    Lifted.compose (Lifted.positiveTurn reversal.positive reversal.initial) reversal.turn =
      Lifted.compose (Lifted.positiveTurn reversal.positive reversal.terminal)
        (Lifted.integerTurns reversal.positive reversal.crossings) := by
  let originalTurn := reversal.original.traversal.turn
  let first := Lifted.positiveTurn reversal.positive reversal.original.traversal.initial.direction
  let last := Lifted.positiveTurn reversal.positive reversal.original.traversal.terminal.direction
  let count := reversal.original.traversal.crossings
  change Lifted.compose last originalTurn.inverse =
    Lifted.compose first (Lifted.integerTurns reversal.positive (-count))
  apply Lifted.compose_right_cancel _ _ originalTurn
  have left : Lifted.compose (Lifted.compose last originalTurn.inverse) originalTurn = last := by
    rewrite [Lifted.compose_assoc, Lifted.inverse_compose, Lifted.compose_zero]
    rfl
  have right : Lifted.compose (Lifted.compose first (Lifted.integerTurns reversal.positive (-count))) originalTurn =
      last := by
    calc
      _ = Lifted.compose (Lifted.compose first originalTurn) (Lifted.integerTurns reversal.positive (-count)) := by
        rewrite [Lifted.compose_assoc,
          Lifted.compose_comm (Lifted.integerTurns reversal.positive (-count)) originalTurn,
          ← Lifted.compose_assoc]
        rfl
      _ = Lifted.compose (Lifted.compose last (Lifted.integerTurns reversal.positive count))
          (Lifted.integerTurns reversal.positive (-count)) :=
        congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns reversal.positive (-count)))
          reversal.original.traversal.initial_compose_turn
      _ = last := by
        rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
        have cancelled : count + -count = 0 := by omega0
        rewrite [cancelled]
        exact Lifted.compose_zero reversal.positive last
  exact left.trans right.symm

/-- An admitted source branch follows the reversed path with its original negative geometric correction. -/
theorem branch_readback {edge : PolynomialEdge} (reversal : Reversal edge parameter) (initial : Lifted parameter)
    (source_eq : initial.direction = reversal.initial) :
    Lifted.compose initial reversal.turn =
      Lifted.compose (Lifted.positiveTurn reversal.positive reversal.terminal)
        (Lifted.integerTurns reversal.positive (initial.winding + reversal.crossings)) := by
  have initial_eq : initial = Lifted.compose (Lifted.positiveTurn reversal.positive reversal.initial)
      (Lifted.integerTurns reversal.positive initial.winding) := by
    apply Lifted.ext
    · exact source_eq.trans (Direction.multiply_one reversal.positive reversal.initial).symm
    · change initial.winding = 0 + initial.winding + Direction.carry reversal.positive reversal.initial Direction.one
      rewrite [Direction.carry_one_right]
      omega0
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn reversal.positive reversal.initial)
          (Lifted.integerTurns reversal.positive initial.winding)) reversal.turn :=
      congrArg (fun turn => Lifted.compose turn reversal.turn) initial_eq
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn reversal.positive reversal.initial) reversal.turn)
        (Lifted.integerTurns reversal.positive initial.winding) := by
      rewrite [Lifted.compose_assoc,
        Lifted.compose_comm (Lifted.integerTurns reversal.positive initial.winding) reversal.turn,
        ← Lifted.compose_assoc]
      rfl
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn reversal.positive reversal.terminal)
          (Lifted.integerTurns reversal.positive reversal.crossings))
        (Lifted.integerTurns reversal.positive initial.winding) :=
      congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns reversal.positive initial.winding))
        reversal.initial_compose_turn
    _ = _ := by
      rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
      have counts : reversal.crossings + initial.winding = initial.winding + reversal.crossings := by omega0
      rewrite [counts]
      rfl

/-- A branch constructed on the descending actual path from a lift on its original retained source ray. -/
abbrev Branch {edge : PolynomialEdge} (reversal : Reversal edge parameter) (initial : Lifted parameter) :=
  Lifted.Branch initial reversal.initial reversal.terminal reversal.turn reversal.crossings

namespace Branch

/-- Construct a descending branch by adopting the original direction caches and negative whole-path correction. -/
@[expose] def ofInitial {edge : PolynomialEdge} (reversal : Reversal edge parameter) (initial : Lifted parameter)
    (initial_eq : initial.direction = reversal.initial) : Branch reversal initial :=
  let final := Lifted.compose initial reversal.turn
  let readback := reversal.branch_readback initial initial_eq
  ⟨initial_eq, final, rfl, by
    change (Lifted.compose initial reversal.turn).direction = reversal.terminal
    rewrite [readback]
    exact Direction.multiply_one reversal.positive reversal.terminal, by
    change (Lifted.compose initial reversal.turn).winding = initial.winding + reversal.crossings
    rewrite [readback, Lifted.compose_winding]
    change 0 + (initial.winding + reversal.crossings) +
      Direction.carry reversal.positive reversal.terminal Direction.one = initial.winding + reversal.crossings
    rewrite [Direction.carry_one_right]
    omega0⟩

/-- Reverse a retained forward branch using its actual final lift as the descending source.

The original initial lift is retained as the descending final cache. The
inverse displacement and negative crossing count come from the same original
comparison, without constructing another traversal or endpoint normalization.
-/
@[expose] def ofBranch {edge : PolynomialEdge} (reversal : Reversal edge parameter)
    {initial : Lifted parameter} (forward : Path.Branch reversal.original.traversal initial) :
    Branch reversal forward.final :=
  ⟨forward.terminal_eq, initial, by
    change initial = Lifted.compose forward.final reversal.original.traversal.turn.inverse
    rewrite [forward.final_eq, Lifted.compose_assoc, Lifted.compose_inverse]
    exact (Lifted.compose_zero reversal.positive initial).symm,
    forward.initial_eq, by
      have winding := forward.winding_eq
      change initial.winding = forward.final.winding - reversal.original.traversal.crossings
      omega0⟩

/-- Reversing a retained forward branch adopts its original initial lift as the final cache. -/
theorem ofBranch_final {edge : PolynomialEdge} (reversal : Reversal edge parameter)
    {initial : Lifted parameter} (forward : Path.Branch reversal.original.traversal initial) :
    (ofBranch reversal forward).final = initial := rfl

section Corrections

variable {edge : PolynomialEdge} {reversal : Reversal edge parameter} {initial : Lifted parameter}

/-- Retain the computed signed correction from this actual descending branch to a selected original terminal lift. -/
@[expose] def correction (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) : Lifted.Correction branch.final target :=
  Lifted.Correction.ofDirections branch.final target (branch.terminal_eq.trans terminal_eq.symm)

/-- The descending branch correction reads the target, original initial winding and negative cached crossings. -/
theorem correction_value (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) :
    (branch.correction target terminal_eq).value = target.winding - (initial.winding + reversal.crossings) := by
  change target.winding - branch.final.winding = _
  rewrite [branch.winding_eq]
  rfl

/-- The selected descending terminal correction vanishes exactly for the actual transported lift. -/
theorem correction_zero_iff (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) :
    (branch.correction target terminal_eq).value = 0 ↔ branch.final = target :=
  (branch.correction target terminal_eq).value_eq_zero_iff

end Corrections

/-- The raw descending reading retains the actual constructed branch's signed winding change and endpoint correction. -/
theorem raw_eq {edge : PolynomialEdge} {reversal : Reversal edge parameter} {initial : Lifted parameter}
    (branch : Branch reversal initial) :
    edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start +
      4 * (branch.final.winding - initial.winding) := by
  have raw := reversal.raw_eq
  have winding := branch.winding_eq
  omega0

end Branch

/-- A closed descending original path retains the negative of the actual forward whole-path integer lift. -/
theorem turn_of_closed {edge : PolynomialEdge} (reversal : Reversal edge parameter)
    (closed : value edge parameter edge.stop = value edge parameter edge.start) :
    reversal.turn = Lifted.integerTurns reversal.positive reversal.crossings := by
  have originalClosed := reversal.original.turn_of_closed closed.symm
  dsimp only [turn]
  rewrite [originalClosed]
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext
    · change (1 : Rational) = 1
      rfl
    · change -(0 : Rational) = 0
      decide
  · change -reversal.original.traversal.crossings - Direction.branchCarry Direction.one Direction.one =
      -reversal.original.traversal.crossings
    rewrite [Direction.branchCarry_of_not_before Direction.one Direction.one (Direction.before_irrefl Direction.one)]
    omega0

/-- The original closed descending raw index equals four times its actual signed lifted winding. -/
theorem closed_raw_eq_four_mul {edge : PolynomialEdge} (reversal : Reversal edge parameter)
    (closed : value edge parameter edge.stop = value edge parameter edge.start) :
    edge.doubledWinding = 4 * reversal.turn.winding := by
  have real := congrArg Pair.re closed
  have imaginary := congrArg Pair.im closed
  change edge.realPart.eval edge.stop = edge.realPart.eval edge.start at real
  change edge.imagPart.eval edge.stop = edge.imagPart.eval edge.start at imaginary
  have phases : quarterPhase edge edge.stop = quarterPhase edge edge.start := by
    unfold quarterPhase
    rewrite [real, imaginary]
    rfl
  have raw := reversal.raw_eq
  rewrite [phases] at raw
  rewrite [reversal.turn_of_closed closed]
  change edge.doubledWinding = 4 * reversal.crossings
  omega0

end Reversal

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding
