module

public import Purelib.Geometry.Rational.Polygon.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Polynomial.Winding.Polygon.Reversal
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Cached reversal of complete original turning chains

The reversal adopts the original chain wholesale, including every original
edge occurrence and its scanner/normalization caches. It materializes the
actual reversed target word and inverse lifted displacement once. Its raw
reading is the original polygon program on that reversed word.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Chain

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Algebra.Quadratic (Pair)

/-- Read the original initial direction cache, normalizing only an entirely empty source. -/
@[expose] def initialDirection {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Direction parameter :=
  match chain with
  | .nil start nonzero => vertexDirection polynomial parameter start nonzero
  | .cons edge _ => edge.traversal.initial.direction

/-- Continue through retained original edge caches to read the actual final edge's terminal direction. -/
@[expose] def terminalAfter {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start finish : Canonical} {vertices : List Canonical} (edge : EdgeComparison polynomial parameter start finish)
    (tail : Chain polynomial parameter positive finish vertices) : Direction parameter :=
  match tail with
  | .nil _ _ => edge.traversal.terminal.direction
  | .cons next remaining => terminalAfter (positive := positive) next remaining

/-- Read the original final direction cache, normalizing only an entirely empty source. -/
@[expose] def terminalDirection {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Direction parameter :=
  match chain with
  | .nil start nonzero => vertexDirection polynomial parameter start nonzero
  | .cons edge tail => terminalAfter (positive := positive) edge tail

/-- The initial cache is the canonical direction of the exact original source polynomial value. -/
theorem initialDirection_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    chain.initialDirection = vertexDirection polynomial parameter start chain.initialNonzero := by
  cases chain with
  | nil _ _ => rfl
  | cons edge tail => exact edge_initial_direction edge _

/-- The actual last edge cache has the canonical direction of the original terminal polynomial value. -/
private theorem terminalAfter_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start finish : Canonical} {vertices : List Canonical} (edge : EdgeComparison polynomial parameter start finish)
    (tail : Chain polynomial parameter positive finish vertices) :
    terminalAfter edge tail = vertexDirection polynomial parameter (Polygon.Chain.terminal finish vertices)
      (terminalNonzero (positive := positive) tail) := by
  induction tail generalizing start with
  | nil finish nonzero => exact edge_terminal_direction edge nonzero
  | cons next remaining retained => exact retained next

/-- The terminal cache is the canonical direction of the exact original terminal polynomial value. -/
theorem terminalDirection_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    chain.terminalDirection = vertexDirection polynomial parameter (Polygon.Chain.terminal start vertices)
      chain.terminalNonzero := by
  cases chain with
  | nil _ _ => rfl
  | cons edge tail => exact terminalAfter_eq edge tail

section Branches

variable {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
  {start : Canonical} {vertices : List Canonical}

/-- The original composed chain carries its actual cached source ray to its cached terminal ray and crossings. -/
theorem initial_compose_turn (chain : Chain polynomial parameter positive start vertices) :
    Lifted.compose (Lifted.positiveTurn positive chain.initialDirection) chain.turn =
      Lifted.compose (Lifted.positiveTurn positive chain.terminalDirection)
        (Lifted.integerTurns positive chain.crossings) := by
  rewrite [chain.initialDirection_eq, chain.terminalDirection_eq]
  exact chain.lift_eq

/-- An arbitrary admitted initial branch adds the whole original chain's cached signed crossing sum. -/
theorem branch_readback (chain : Chain polynomial parameter positive start vertices) (initial : Lifted parameter)
    (initial_eq : initial.direction = chain.initialDirection) :
    Lifted.compose initial chain.turn = Lifted.compose (Lifted.positiveTurn positive chain.terminalDirection)
      (Lifted.integerTurns positive (initial.winding + chain.crossings)) := by
  have initial_lift : initial = Lifted.compose (Lifted.positiveTurn positive chain.initialDirection)
      (Lifted.integerTurns positive initial.winding) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact initial_eq
    · change initial.winding = 0 + initial.winding
      omega0
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive chain.initialDirection)
          (Lifted.integerTurns positive initial.winding)) chain.turn :=
      congrArg (fun turn => Lifted.compose turn chain.turn) initial_lift
    _ = _ := by
      rewrite [Lifted.compose_assoc,
        Lifted.compose_comm (Lifted.integerTurns positive initial.winding) chain.turn, ← Lifted.compose_assoc,
        chain.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
      have counts : chain.crossings + initial.winding = initial.winding + chain.crossings := by omega0
      rewrite [counts]
      rfl

/-- A branch along one original finite chain retaining its original endpoint caches and supplied source lift. -/
abbrev Branch (chain : Chain polynomial parameter positive start vertices) (initial : Lifted parameter) :=
  Lifted.Branch initial chain.initialDirection chain.terminalDirection chain.turn chain.crossings

namespace Branch

/-- Construct a branch along the whole original chain without rescanning or renormalizing its edges. -/
@[expose] def ofInitial (chain : Chain polynomial parameter positive start vertices) (initial : Lifted parameter)
    (initial_eq : initial.direction = chain.initialDirection) : Branch chain initial :=
  let final := Lifted.compose initial chain.turn
  let readback := chain.branch_readback initial initial_eq
  ⟨initial_eq, final, rfl, by
    change (Lifted.compose initial chain.turn).direction = chain.terminalDirection
    rewrite [readback, Lifted.compose_integerTurns]
    rfl, by
    change (Lifted.compose initial chain.turn).winding = initial.winding + chain.crossings
    rewrite [readback, Lifted.compose_integerTurns]
    change 0 + (initial.winding + chain.crossings) = initial.winding + chain.crossings
    omega0⟩

/-- Concatenate two original chain branches with matching intermediate lifts.

Both original chains retain their edge caches, and the result adopts the
second branch's final lift directly. The signed crossing readback uses the
independently computed crossing sums of those same chains.
-/
@[expose] def append {remaining : List Canonical}
    {firstChain : Chain polynomial parameter positive start vertices}
    {secondChain : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining}
    {initial middle : Lifted parameter} (first : Branch firstChain initial)
    (second : Branch secondChain middle) (matching : first.final = middle) :
    Branch (firstChain.append secondChain) initial := by
  have initialCache : (firstChain.append secondChain).initialDirection = firstChain.initialDirection :=
    (firstChain.append secondChain).initialDirection_eq.trans firstChain.initialDirection_eq.symm
  have terminalCache : secondChain.terminalDirection = (firstChain.append secondChain).terminalDirection := by
    rewrite [secondChain.terminalDirection_eq, (firstChain.append secondChain).terminalDirection_eq]
    have sameDirection : ∀ (left right : Canonical)
        (leftNonzero : vertexValue polynomial parameter left ≠ 0)
        (rightNonzero : vertexValue polynomial parameter right ≠ 0), left = right →
          vertexDirection polynomial parameter left leftNonzero =
            vertexDirection polynomial parameter right rightNonzero := by
      intro left right leftNonzero rightNonzero same
      cases same
      rfl
    exact sameDirection _ _ _ _ (Polygon.Chain.terminal_append start vertices remaining).symm
  exact ⟨first.initial_eq.trans initialCache.symm, second.final, by
    calc
      second.final = Lifted.compose middle secondChain.turn := second.final_eq
      _ = Lifted.compose first.final secondChain.turn :=
        congrArg (fun lift => Lifted.compose lift secondChain.turn) matching.symm
      _ = Lifted.compose (Lifted.compose initial firstChain.turn) secondChain.turn :=
        congrArg (fun lift => Lifted.compose lift secondChain.turn) first.final_eq
      _ = Lifted.compose initial (Lifted.compose firstChain.turn secondChain.turn) :=
        Lifted.compose_assoc initial firstChain.turn secondChain.turn
      _ = Lifted.compose initial (firstChain.append secondChain).turn :=
        congrArg (Lifted.compose initial) (firstChain.turn_append secondChain).symm,
    second.terminal_eq.trans terminalCache, by
      rewrite [second.winding_eq, ← matching, first.winding_eq, firstChain.crossings_append secondChain]
      exact Purelib.Data.Int.Arithmetic.add_assoc _ _ _⟩

/-- Concatenation retains the actual final lift of the supplied second branch. -/
theorem append_final {remaining : List Canonical}
    {firstChain : Chain polynomial parameter positive start vertices}
    {secondChain : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining}
    {initial middle : Lifted parameter} (first : Branch firstChain initial)
    (second : Branch secondChain middle) (matching : first.final = middle) :
    (first.append second matching).final = second.final := rfl

variable {chain : Chain polynomial parameter positive start vertices} {initial : Lifted parameter}

/-- Retain the signed correction from the original forward-chain branch to a selected terminal lift. -/
@[expose] def correction (branch : Branch chain initial) (target : Lifted parameter)
    (terminal_eq : target.direction = chain.terminalDirection) : Lifted.Correction branch.final target :=
  Lifted.Correction.ofDirections branch.final target (branch.terminal_eq.trans terminal_eq.symm)

/-- The original whole-chain correction reads the initial winding and the same independently computed crossings. -/
theorem correction_value (branch : Branch chain initial) (target : Lifted parameter)
    (terminal_eq : target.direction = chain.terminalDirection) :
    (branch.correction target terminal_eq).value = target.winding - (initial.winding + chain.crossings) := by
  change target.winding - branch.final.winding = _
  rewrite [branch.winding_eq]
  rfl

/-- The forward-chain terminal correction vanishes exactly for the actual transported original branch. -/
theorem correction_zero_iff (branch : Branch chain initial) (target : Lifted parameter)
    (terminal_eq : target.direction = chain.terminalDirection) :
    (branch.correction target terminal_eq).value = 0 ↔ branch.final = target :=
  (branch.correction target terminal_eq).value_eq_zero_iff

/-- The actual original raw chain reading agrees with its transported branch change and endpoint phases. -/
theorem raw_eq (branch : Branch chain initial) :
    Winding.Polygon.Basic.chainRaw polynomial start vertices =
      vertexQuarterPhase polynomial (Polygon.Chain.terminal start vertices) - vertexQuarterPhase polynomial start +
        4 * (branch.final.winding - initial.winding) := by
  have raw := chain.raw_eq
  have winding := branch.winding_eq
  omega0

end Branch

end Branches

namespace Reversal

set_option genInjectivity false in
/-- Retained reversed starting vertex and ordered reversed target word of an original turning chain. -/
structure Word (start : Canonical) (vertices : List Canonical) where
  /-- The cached actual source of the reversed word. -/
  source : Canonical
  /-- The reversed source is the original chain's terminal source. -/
  source_eq : source = Polygon.Chain.terminal start vertices
  /-- The cached ordered original vertices traversed in reverse. -/
  targets : List Canonical
  /-- The cached targets are the actual reversed original word, including repeated occurrences. -/
  targets_eq : targets = Polygon.Chain.reversedTargets start vertices

set_option genInjectivity false in
/-- Retained reversed initial and terminal directions read from the original chain's endpoint caches. -/
structure Endpoints {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (original : Chain polynomial parameter positive start vertices) where
  /-- The actual reversed source direction read from the original terminal cache. -/
  initial : Direction parameter
  /-- The source direction is the same retained original terminal direction. -/
  initial_eq : initial = original.terminalDirection
  /-- The actual reversed terminal direction read from the original initial cache. -/
  terminal : Direction parameter
  /-- The terminal direction is the same retained original initial direction. -/
  terminal_eq : terminal = original.initialDirection

set_option genInjectivity false in
/-- Retained negated crossing count and inverse lifted displacement of an original turning chain. -/
structure Displacement {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (original : Chain polynomial parameter positive start vertices) where
  /-- The cached signed geometric correction of the reversed whole path. -/
  crossings : Int
  /-- Reversal negates the original whole-path crossing correction. -/
  crossings_eq : crossings = -original.crossings
  /-- The cached actual signed inverse of the original complete lifted displacement. -/
  turn : Lifted parameter
  /-- The cached reversed displacement is the inverse of the actual original displacement. -/
  turn_eq : turn = original.turn.inverse

end Reversal

set_option genInjectivity false in
/-- A cached signed reversal retaining its complete original chain and actual reversed vertex word.

The source/target directions come from the original endpoint caches. The
crossing correction and inverse lift are computed from the same original
chain, preserving every occurrence and its original whole-edge certificates.
-/
structure Reversal (polynomial : CoefficientPolynomial) (parameter : Rational) (positive : 0 < parameter)
    (start : Canonical) (vertices : List Canonical) where
  /-- The exact original chain, including all original edge caches and occurrences. -/
  original : Chain polynomial parameter positive start vertices
  /-- The cached reversed source vertex and ordered reversed target word. -/
  word : Reversal.Word start vertices
  /-- The cached reversed initial and terminal endpoint directions. -/
  endpoints : Reversal.Endpoints original
  /-- The cached negated crossings and inverse lifted displacement. -/
  displacement : Reversal.Displacement original

constructive_injectivity Reversal

/-- Reverse a complete original compared chain while retaining every actual edge certificate and normalization cache. -/
@[expose] def reverse {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Reversal polynomial parameter positive start vertices :=
  let source := Polygon.Chain.terminal start vertices
  let targets := Polygon.Chain.reversedTargets start vertices
  let initial := chain.terminalDirection
  let terminal := chain.initialDirection
  let crossings := -chain.crossings
  let displacement := chain.turn.inverse
  ⟨chain, ⟨source, rfl, targets, rfl⟩, ⟨initial, rfl, terminal, rfl⟩, ⟨crossings, rfl, displacement, rfl⟩⟩

namespace Reversal

/-- The cached actual source of the reversed word. -/
abbrev source {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : Canonical :=
  reversal.word.source

/-- The reversed source is the original chain's terminal source. -/
theorem source_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.source = Polygon.Chain.terminal start vertices :=
  reversal.word.source_eq

/-- The cached ordered original vertices traversed in reverse. -/
abbrev targets {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : List Canonical :=
  reversal.word.targets

/-- The cached targets are the actual reversed original word, including repeated occurrences. -/
theorem targets_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.targets = Polygon.Chain.reversedTargets start vertices :=
  reversal.word.targets_eq

/-- The actual reversed source direction read from the original terminal cache. -/
abbrev initial {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : Direction parameter :=
  reversal.endpoints.initial

/-- The source direction is the same retained original terminal direction. -/
theorem initial_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.initial = reversal.original.terminalDirection :=
  reversal.endpoints.initial_eq

/-- The actual reversed terminal direction read from the original initial cache. -/
abbrev terminal {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : Direction parameter :=
  reversal.endpoints.terminal

/-- The terminal direction is the same retained original initial direction. -/
theorem terminal_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.terminal = reversal.original.initialDirection :=
  reversal.endpoints.terminal_eq

/-- The cached signed geometric correction of the reversed whole path. -/
abbrev crossings {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : Int :=
  reversal.displacement.crossings

/-- Reversal negates the original whole-path crossing correction. -/
theorem crossings_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.crossings = -reversal.original.crossings :=
  reversal.displacement.crossings_eq

/-- The cached actual signed inverse of the original complete lifted displacement. -/
abbrev turn {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) : Lifted parameter :=
  reversal.displacement.turn

/-- The cached reversed displacement is the inverse of the actual original displacement. -/
theorem turn_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) :
    reversal.turn = reversal.original.turn.inverse :=
  reversal.displacement.turn_eq

/-- Adopt the same complete cached reversal at an equal original vertex word. -/
def castVertices {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {before after : List Canonical}
    (original : Reversal polynomial parameter positive start before) (same : before = after) :
    Reversal polynomial parameter positive start after := by
  cases same
  exact original

/-- Vertex-word transport retains the complete original forward chain cache. -/
theorem castVertices_original {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {before after : List Canonical}
    (original : Reversal polynomial parameter positive start before) (same : before = after) :
    HEq (original.castVertices same).original original.original := by
  cases same
  exact HEq.trans (by rfl) (HEq.refl _)

/-- Vertex-word transport retains the complete signed reversed displacement. -/
theorem castVertices_turn {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {before after : List Canonical}
    (original : Reversal polynomial parameter positive start before) (same : before = after) :
    (original.castVertices same).turn = original.turn := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- The cached complete reversal has the negative raw reading on the actual reversed original vertex word. -/
theorem raw_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices) :
    Winding.Polygon.Basic.chainRaw polynomial reversal.source reversal.targets =
      -Winding.Polygon.Basic.chainRaw polynomial start vertices := by
  rewrite [reversal.source_eq, reversal.targets_eq]
  exact Winding.Polygon.Reversal.chainRaw_reverse polynomial start vertices

/-- The cached reversed word has its original endpoint correction and computed negative geometric crossings. -/
theorem raw_eq_crossings {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices) :
    Winding.Polygon.Basic.chainRaw polynomial reversal.source reversal.targets =
      vertexQuarterPhase polynomial start - vertexQuarterPhase polynomial reversal.source + 4 * reversal.crossings := by
  have raw := reversal.raw_eq
  have original := reversal.original.raw_eq
  rewrite [← reversal.source_eq] at original
  rewrite [reversal.crossings_eq]
  omega0

/-- Reversing an original concatenation composes the cached reversed displacements in reversed order. -/
theorem reverse_append_turn {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices remaining : List Canonical}
    (first : Chain polynomial parameter positive start vertices)
    (second : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining) :
    (reverse (append first second)).turn = Lifted.compose (reverse second).turn (reverse first).turn := by
  change (append first second).turn.inverse = Lifted.compose second.turn.inverse first.turn.inverse
  have composed := congrArg Lifted.inverse (turn_append first second)
  exact composed.trans ((Lifted.inverse_compose_eq first.turn second.turn).trans
    (Lifted.compose_comm first.turn.inverse second.turn.inverse))

/-- The reversed source lift reaches the original initial cache with its computed negative whole-chain crossings. -/
theorem initial_compose_turn {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices) :
    Lifted.compose (Lifted.positiveTurn positive reversal.initial) reversal.turn =
      Lifted.compose (Lifted.positiveTurn positive reversal.terminal)
        (Lifted.integerTurns positive reversal.crossings) := by
  rewrite [reversal.initial_eq, reversal.terminal_eq, reversal.turn_eq, reversal.crossings_eq]
  let first := Lifted.positiveTurn positive reversal.original.initialDirection
  let last := Lifted.positiveTurn positive reversal.original.terminalDirection
  let count := reversal.original.crossings
  have original : Lifted.compose first reversal.original.turn =
      Lifted.compose last (Lifted.integerTurns positive count) := by
    dsimp only [first, last, count]
    rewrite [initialDirection_eq, terminalDirection_eq]
    exact reversal.original.lift_eq
  apply Lifted.compose_right_cancel _ _ reversal.original.turn
  have left : Lifted.compose (Lifted.compose last reversal.original.turn.inverse) reversal.original.turn = last := by
    rewrite [Lifted.compose_assoc, Lifted.inverse_compose, Lifted.compose_zero]
    rfl
  have right : Lifted.compose
      (Lifted.compose first (Lifted.integerTurns positive (-count))) reversal.original.turn = last := by
    calc
      _ = Lifted.compose (Lifted.compose first reversal.original.turn) (Lifted.integerTurns positive (-count)) := by
        rewrite [Lifted.compose_assoc,
          Lifted.compose_comm (Lifted.integerTurns positive (-count)) reversal.original.turn,
          ← Lifted.compose_assoc]
        rfl
      _ = Lifted.compose (Lifted.compose last (Lifted.integerTurns positive count))
          (Lifted.integerTurns positive (-count)) :=
        congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns positive (-count))) original
      _ = last := by
        rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
        have cancelled : count + -count = 0 := by omega0
        rewrite [cancelled]
        exact Lifted.compose_zero positive last
  exact left.trans right.symm

/-- An admitted initial branch follows the reversed original word with its actual negative crossing correction. -/
theorem branch_readback {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    (initial : Lifted parameter) (source_eq : initial.direction = reversal.initial) :
    Lifted.compose initial reversal.turn =
      Lifted.compose (Lifted.positiveTurn positive reversal.terminal)
        (Lifted.integerTurns positive (initial.winding + reversal.crossings)) := by
  have initial_eq : initial = Lifted.compose (Lifted.positiveTurn positive reversal.initial)
      (Lifted.integerTurns positive initial.winding) := by
    apply Lifted.ext
    · exact source_eq.trans (Direction.multiply_one positive reversal.initial).symm
    · change initial.winding = 0 + initial.winding + Direction.carry positive reversal.initial Direction.one
      rewrite [Direction.carry_one_right]
      omega0
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive reversal.initial)
          (Lifted.integerTurns positive initial.winding)) reversal.turn :=
      congrArg (fun turn => Lifted.compose turn reversal.turn) initial_eq
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive reversal.initial) reversal.turn)
        (Lifted.integerTurns positive initial.winding) := by
      rewrite [Lifted.compose_assoc,
        Lifted.compose_comm (Lifted.integerTurns positive initial.winding) reversal.turn,
        ← Lifted.compose_assoc]
      rfl
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive reversal.terminal)
          (Lifted.integerTurns positive reversal.crossings))
        (Lifted.integerTurns positive initial.winding) :=
      congrArg (fun turn => Lifted.compose turn (Lifted.integerTurns positive initial.winding))
        reversal.initial_compose_turn
    _ = _ := by
      rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose]
      have counts : reversal.crossings + initial.winding = initial.winding + reversal.crossings := by omega0
      rewrite [counts]
      rfl

/-- A branch transported along the reversed word with its original chain and initial lift retained as indices. -/
abbrev Branch {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (reversal : Reversal polynomial parameter positive start vertices) (initial : Lifted parameter) :=
  Lifted.Branch initial reversal.initial reversal.terminal reversal.turn reversal.crossings

namespace Branch

/-- Transport an admitted initial branch using the exact cached inverse of the complete original chain. -/
@[expose] def ofInitial {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    (initial : Lifted parameter) (initial_eq : initial.direction = reversal.initial) : Branch reversal initial :=
  let final := Lifted.compose initial reversal.turn
  let readback := reversal.branch_readback initial initial_eq
  ⟨initial_eq, final, rfl, by
    change (Lifted.compose initial reversal.turn).direction = reversal.terminal
    rewrite [readback]
    exact Direction.multiply_one positive reversal.terminal, by
    change (Lifted.compose initial reversal.turn).winding = initial.winding + reversal.crossings
    rewrite [readback, Lifted.compose_winding]
    change 0 + (initial.winding + reversal.crossings) + Direction.carry positive reversal.terminal Direction.one =
      initial.winding + reversal.crossings
    rewrite [Direction.carry_one_right]
    omega0⟩

/-- Reverse an original branch using its retained final and initial lifts.

The supplied reversal retains the original chain and its inverse displacement.
The resulting branch starts at the forward final lift, adopts the original
initial lift as its final cache, and uses the reversed crossing count.
-/
@[expose] def ofBranch {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    {initial : Lifted parameter} (forward : Chain.Branch reversal.original initial) : Branch reversal forward.final :=
  ⟨forward.terminal_eq.trans reversal.initial_eq.symm, initial, by
    symm
    rewrite [reversal.turn_eq, forward.final_eq, Lifted.compose_assoc, Lifted.compose_inverse]
    exact Lifted.compose_zero positive initial,
    forward.initial_eq.trans reversal.terminal_eq.symm, by
      have winding := forward.winding_eq
      have crossings := reversal.crossings_eq
      omega0⟩

/-- The reversed branch retains the original initial lift as its final cache. -/
theorem ofBranch_final {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    {initial : Lifted parameter} (forward : Chain.Branch reversal.original initial) :
    (ofBranch reversal forward).final = initial := rfl

section Corrections

variable {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
  {start : Canonical} {vertices : List Canonical} {reversal : Reversal polynomial parameter positive start vertices}
  {initial : Lifted parameter}

/-- Retain the signed correction from the actual reversed whole-chain branch to a selected original terminal lift. -/
@[expose] def correction (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) : Lifted.Correction branch.final target :=
  Lifted.Correction.ofDirections branch.final target (branch.terminal_eq.trans terminal_eq.symm)

/-- The whole-chain correction uses the supplied initial winding and the same retained negative crossing sum. -/
theorem correction_value (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) :
    (branch.correction target terminal_eq).value = target.winding - (initial.winding + reversal.crossings) := by
  change target.winding - branch.final.winding = _
  rewrite [branch.winding_eq]
  rfl

/-- The selected reversed-chain correction vanishes exactly when the target is the actual transported branch. -/
theorem correction_zero_iff (branch : Branch reversal initial) (target : Lifted parameter)
    (terminal_eq : target.direction = reversal.terminal) :
    (branch.correction target terminal_eq).value = 0 ↔ branch.final = target :=
  (branch.correction target terminal_eq).value_eq_zero_iff

end Corrections

/-- The original program on the cached reversed word reads the constructed branch change and endpoint correction. -/
theorem raw_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} {reversal : Reversal polynomial parameter positive start vertices}
    {initial : Lifted parameter} (branch : Branch reversal initial) :
    Winding.Polygon.Basic.chainRaw polynomial reversal.source reversal.targets =
      vertexQuarterPhase polynomial start - vertexQuarterPhase polynomial reversal.source +
        4 * (branch.final.winding - initial.winding) := by
  have raw := reversal.raw_eq_crossings
  have winding := branch.winding_eq
  omega0

end Branch

/-- Reversing a closed original chain retains the negative of its actual whole-path integer lift. -/
theorem turn_of_closed {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    (closed : vertexValue polynomial parameter (Polygon.Chain.terminal start vertices) =
      vertexValue polynomial parameter start) :
    reversal.turn = Lifted.integerTurns positive reversal.crossings := by
  rewrite [reversal.turn_eq, reversal.original.turn_of_closed closed, reversal.crossings_eq]
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext
    · change (1 : Rational) = 1
      rfl
    · change -(0 : Rational) = 0
      decide
  · change -reversal.original.crossings - Direction.branchCarry Direction.one Direction.one =
      -reversal.original.crossings
    rewrite [Direction.branchCarry_of_not_before Direction.one Direction.one (Direction.before_irrefl Direction.one)]
    omega0

/-- The raw reading on a cached closed reversed word equals four times its actual negative signed lifted winding. -/
theorem closed_raw_eq_four_mul {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (reversal : Reversal polynomial parameter positive start vertices)
    (closed : vertexValue polynomial parameter (Polygon.Chain.terminal start vertices) =
      vertexValue polynomial parameter start) :
    Winding.Polygon.Basic.chainRaw polynomial reversal.source reversal.targets = 4 * reversal.turn.winding := by
  have phases : vertexQuarterPhase polynomial (Polygon.Chain.terminal start vertices) =
      vertexQuarterPhase polynomial start := by
    have real := congrArg Pair.re closed
    have imaginary := congrArg Pair.im closed
    change (polynomial.eval (Polygon.Chain.terminal start vertices)).re = (polynomial.eval start).re at real
    change (polynomial.eval (Polygon.Chain.terminal start vertices)).im = (polynomial.eval start).im at imaginary
    unfold vertexQuarterPhase
    rewrite [real, imaginary]
    rfl
  have raw := reversal.raw_eq_crossings
  have sourcePhase := (congrArg (vertexQuarterPhase polynomial) reversal.source_eq).trans phases
  rewrite [sourcePhase] at raw
  rewrite [reversal.turn_of_closed closed]
  change Winding.Polygon.Basic.chainRaw polynomial reversal.source reversal.targets = 4 * reversal.crossings
  omega0

end Reversal

end Purelib.Geometry.Rational.Polygon.Turning.Chain
