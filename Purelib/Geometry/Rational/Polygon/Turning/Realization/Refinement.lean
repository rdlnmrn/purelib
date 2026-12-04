module

public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Arc
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Winding.Polygon.Reversal
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Data.List.Path
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Joined and reversed original coordinate realizations

An original realization owns its positive segment comparisons. Its original
reversal owns the complete descending scanner observations. A refinement
retains these same owners and materializes only their actual joined or
reversed coordinate word. Endpoint rays type each join, while raw and branch
readings are derived from the original scanners.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Winding.Polygon

variable {parameter : Rational} {positive : 0 < parameter}

/-- The reversal cache retains the original positive realization's exact coordinate chain. -/
abbrev Reversed {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) :=
  Chain.Reversal coordinatePolynomial parameter positive (point base) original.points

set_option genInjectivity false in
/-- A coordinate refinement retains original realization caches and exact typed joins or whole-word reversals.

Realization retains positive corner or angular segments and their original
entry list; Chain.Reversal retains the descending scanner of one such chain.
This refinement adds actual concatenation and reversal between supplied
endpoint rays without replacing either owner or any original edge cache.
Joined and reversed coordinate words are stored once with their equations.
-/
inductive Refinement (positive : 0 < parameter) :
    Direction parameter → Direction parameter → List Canonical → Type 1
  /-- The empty actual coordinate word retains its same original nonzero normalized ray. -/
  | empty (base : Direction parameter) : Refinement positive base base []
  /-- Adopt the same complete original positive coordinate realization and cache its displayed points. -/
  | forward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
      (original : Realization positive turns base entries) (vertices : List Canonical)
      (vertices_eq : vertices = original.points) : Refinement positive base original.terminal vertices
  /-- Adopt a supplied reversal of that same complete original realization. -/
  | backward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
      (original : Realization positive turns base entries) (cachedReverse : Reversed original)
      (original_eq : cachedReverse.original = original.chain) :
      Refinement positive original.terminal base cachedReverse.targets
  /-- Join two original refinements at their same actual indexed coordinate ray. -/
  | joined {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
      (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
      (vertices : List Canonical) (vertices_eq : vertices = leftVertices ++ rightVertices) :
      Refinement positive first last vertices
  /-- Reverse the same original refinement and retain its actual reversed coordinate word. -/
  | reversed {first last : Direction parameter} {originalVertices : List Canonical}
      (original : Refinement positive first last originalVertices) (vertices : List Canonical)
      (vertices_eq : vertices = Polygon.Chain.reversedTargets (point first) originalVertices) :
      Refinement positive last first vertices

constructive_injectivity Refinement

namespace Refinement

/-- Read the actual stored word while retaining every original realization and reversal cache. -/
@[expose] def points : {first last : Direction parameter} → {vertices : List Canonical} →
    Refinement positive first last vertices → List Canonical
  | _, _, _, .empty _ => []
  | _, _, _, .forward _ vertices _ => vertices
  | _, _, _, .backward _ cachedReverse _ => cachedReverse.targets
  | _, _, _, .joined _ _ vertices _ => vertices
  | _, _, _, .reversed _ vertices _ => vertices

/-- The displayed coordinate word is the same retained original bounded word index. -/
theorem points_eq {first last : Direction parameter} {vertices : List Canonical}
    (value : Refinement positive first last vertices) : value.points = vertices := by
  cases value <;> rfl

/-- Cache the displayed points of a supplied complete original coordinate realization once. -/
@[expose] def ofOriginal {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) :
    Refinement positive base original.terminal original.points :=
  let vertices := original.points
  .forward original vertices rfl

/-- Materialize a joined coordinate word once while retaining both supplied original refinements. -/
@[expose] def append {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices) :
    Refinement positive first last (leftVertices ++ rightVertices) :=
  let vertices := leftVertices ++ rightVertices
  .joined left right vertices rfl

/-- Materialize the actual reversed whole word once while retaining its same original refinement. -/
@[expose] def reverse {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    Refinement positive last first (Polygon.Chain.reversedTargets (point first) vertices) :=
  let reversed := Polygon.Chain.reversedTargets (point first) vertices
  .reversed original reversed rfl

/-- Transport only the displayed endpoint rays while retaining the same original coordinate word and caches. -/
def cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) : Refinement positive otherFirst otherLast vertices := by
  cases first_eq
  cases last_eq
  exact original

/-- Reflexive endpoint transport retains the original refinement. -/
theorem cast_rfl {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    original.cast rfl rfl = original := (rfl)

/-- Read the independently compared displacement of the original pieces with their actual signed operations. -/
@[expose] def turn : {first last : Direction parameter} → {vertices : List Canonical} →
    Refinement positive first last vertices → Lifted parameter
  | _, _, _, .empty _ => Lifted.zero positive
  | _, _, _, .forward original _ _ => original.chain.turn
  | _, _, _, .backward _ cachedReverse _ => cachedReverse.turn
  | _, _, _, .joined left right _ _ => Lifted.compose left.turn right.turn
  | _, _, _, .reversed original _ _ => original.turn.inverse

/-- Read the original scanner cuts with their actual joined or reversed occurrence signs. -/
@[expose] def crossings : {first last : Direction parameter} → {vertices : List Canonical} →
    Refinement positive first last vertices → Int
  | _, _, _, .empty _ => 0
  | _, _, _, .forward original _ _ => original.chain.crossings
  | _, _, _, .backward _ cachedReverse _ => cachedReverse.crossings
  | _, _, _, .joined left right _ _ => left.crossings + right.crossings
  | _, _, _, .reversed original _ _ => -original.crossings

/-- Every refinement's actual coordinate word ends at its same retained indexed ray. -/
theorem terminal_eq {first last : Direction parameter} {vertices : List Canonical}
    (value : Refinement positive first last vertices) :
    Polygon.Chain.terminal (point first) value.points = point last := by
  induction value with
  | empty base => rfl
  | @forward Item turns base entries original vertices vertices_eq =>
    rewrite [points, vertices_eq]
    exact original.terminal_point
  | @backward Item turns base entries original cachedReverse original_eq =>
    have source := cachedReverse.source_eq.trans original.terminal_point
    have terminal := Polygon.Chain.terminal_reversedTargets (point base) original.points
    exact (congrArg (fun start => Polygon.Chain.terminal start cachedReverse.targets) source.symm).trans
      ((congrArg (Polygon.Chain.terminal cachedReverse.source) cachedReverse.targets_eq).trans
        ((congrArg (fun start => Polygon.Chain.terminal start
          (Polygon.Chain.reversedTargets (point base) original.points)) cachedReverse.source_eq).trans terminal))
  | joined left right vertices vertices_eq left_eq right_eq =>
    have displayed := congrArg₂ (fun left right : List Canonical => left ++ right)
      left.points_eq.symm right.points_eq.symm
    rewrite [points, vertices_eq, displayed, Polygon.Chain.terminal_append, left_eq]
    exact right_eq
  | @reversed first last originalVertices original vertices vertices_eq retained =>
    rewrite [points, vertices_eq, ← original.points_eq]
    exact (congrArg (fun start => Polygon.Chain.terminal start
      (Polygon.Chain.reversedTargets (point first) original.points)) retained.symm).trans
      (Polygon.Chain.terminal_reversedTargets (point first) original.points)

/-- The literal scanner of a refinement reads its endpoint quarter phases and independently computed cuts. -/
theorem raw_eq {first last : Direction parameter} {vertices : List Canonical}
    (value : Refinement positive first last vertices) :
    Basic.chainRaw coordinatePolynomial (point first) value.points =
      vertexQuarterPhase coordinatePolynomial (point last) - vertexQuarterPhase coordinatePolynomial (point first) +
        4 * value.crossings := by
  induction value with
  | empty base => dsimp only [points, crossings, Basic.chainRaw]; ring1
  | @forward Item turns base entries original vertices vertices_eq =>
    dsimp only [points, crossings]
    rewrite [vertices_eq]
    exact original.chain.raw_eq.trans (congrArg (fun phase =>
      phase - vertexQuarterPhase coordinatePolynomial (point base) + 4 * original.chain.crossings)
      (congrArg (vertexQuarterPhase coordinatePolynomial) original.terminal_point))
  | @backward Item turns base entries original cachedReverse original_eq =>
    dsimp only [points, crossings]
    have source := cachedReverse.source_eq.trans original.terminal_point
    have raw := cachedReverse.raw_eq_crossings
    exact (congrArg (fun start => Basic.chainRaw coordinatePolynomial start cachedReverse.targets) source).symm.trans
      (raw.trans (congrArg (fun start => vertexQuarterPhase coordinatePolynomial (point base) -
        vertexQuarterPhase coordinatePolynomial start + 4 * cachedReverse.crossings) source))
  | joined left right vertices vertices_eq left_eq right_eq =>
    have displayed := congrArg₂ (fun left right : List Canonical => left ++ right)
      left.points_eq.symm right.points_eq.symm
    dsimp only [points, crossings]
    rewrite [vertices_eq, displayed, Basic.chainRaw_append, left.terminal_eq, left_eq, right_eq]
    change _ = _ + 4 * (left.crossings + right.crossings)
    ring1
  | @reversed first last originalVertices original vertices vertices_eq retained =>
    have source := original.terminal_eq
    have raw := Reversal.chainRaw_reverse coordinatePolynomial (point first) original.points
    have start := congrArg (fun start => Basic.chainRaw coordinatePolynomial start
      (Polygon.Chain.reversedTargets (point first) original.points)) source
    dsimp only [points, crossings]
    rewrite [vertices_eq]
    have word := congrArg (fun entries => Basic.chainRaw coordinatePolynomial (point last)
      (Polygon.Chain.reversedTargets (point first) entries)) original.points_eq
    exact word.symm.trans (start.symm.trans (raw.trans ((congrArg (fun reading : Int => -reading) retained).trans (by
      ring1))))

/-- Two actually compared endpoint branches add their same retained independent crossing counts. -/
private theorem branches_compose (first middle last : Direction parameter) (left right : Lifted parameter)
    (leftCount rightCount : Int)
    (left_eq : Lifted.compose (Lifted.positiveTurn positive first) left =
      Lifted.compose (Lifted.positiveTurn positive middle) (Lifted.integerTurns positive leftCount))
    (right_eq : Lifted.compose (Lifted.positiveTurn positive middle) right =
      Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive rightCount)) :
    Lifted.compose (Lifted.positiveTurn positive first) (Lifted.compose left right) =
      Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive (leftCount + rightCount)) := by
  rewrite [← Lifted.compose_assoc, left_eq, Lifted.compose_assoc,
    Lifted.compose_comm (Lifted.integerTurns positive leftCount) right, ← Lifted.compose_assoc,
    right_eq, Lifted.compose_assoc, Lifted.integerTurns_compose]
  exact congrArg (fun count => Lifted.compose (Lifted.positiveTurn positive last)
    (Lifted.integerTurns positive count)) (by ring1)

/-- A refinement transports its initial branch using its actual original scanner crossings. -/
theorem branch_eq {first last : Direction parameter} {vertices : List Canonical}
    (value : Refinement positive first last vertices) :
    Lifted.compose (Lifted.positiveTurn positive first) value.turn =
      Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive value.crossings) := by
  induction value with
  | empty base => exact (Lifted.compose_zero positive _).trans (Lifted.compose_zero positive _).symm
  | @forward Item turns base entries original vertices vertices_eq =>
    have branch := original.chain.initial_compose_turn
    rewrite [original.chain_initial, original.chain_terminal] at branch
    exact branch
  | @backward Item turns base entries original cachedReverse original_eq =>
    have first := cachedReverse.initial_eq.trans
      ((congrArg (fun chain => chain.terminalDirection) original_eq).trans original.chain_terminal)
    have last := cachedReverse.terminal_eq.trans
      ((congrArg (fun chain => chain.initialDirection) original_eq).trans original.chain_initial)
    have branch := cachedReverse.initial_compose_turn
    rewrite [first, last] at branch
    exact branch
  | joined left right vertices vertices_eq left_eq right_eq =>
    exact branches_compose _ _ _ _ _ _ _ left_eq right_eq
  | @reversed first last originalVertices original vertices vertices_eq retained =>
    apply Lifted.compose_right_cancel _ _ original.turn
    have left : Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive last) original.turn.inverse) original.turn =
        Lifted.positiveTurn positive last := by
      rewrite [Lifted.compose_assoc, Lifted.inverse_compose, Lifted.compose_zero]
      rfl
    have right : Lifted.compose
        (Lifted.compose (Lifted.positiveTurn positive first) (Lifted.integerTurns positive (-original.crossings)))
        original.turn = Lifted.positiveTurn positive last := by
      rewrite [Lifted.compose_assoc, Lifted.compose_comm (Lifted.integerTurns positive (-original.crossings)),
        ← Lifted.compose_assoc, retained, Lifted.compose_assoc, Lifted.integerTurns_compose]
      have cancelled : original.crossings + -original.crossings = 0 := by ring1
      rewrite [cancelled]
      exact Lifted.compose_zero positive _
    exact left.trans right.symm

/-- The independently scanned refinement retains its actual initial cut carry beside the complete turn winding.

The same branch equation covers every retained forward, reversed and joined
piece. Its original initial ray and full turn determine the count; an
included-ray convention is not silently substituted for another base.
-/
theorem crossings_eq_carry {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    original.crossings = original.turn.winding + Direction.carry positive first original.turn.direction := by
  have counts := congrArg Lifted.winding original.branch_eq
  change 0 + original.turn.winding + Direction.carry positive first original.turn.direction =
    0 + original.crossings + Direction.carry positive last Direction.one at counts
  rewrite [Direction.carry_one_right] at counts
  exact ((by ring1 : original.turn.winding + Direction.carry positive first original.turn.direction =
    0 + original.turn.winding + Direction.carry positive first original.turn.direction).trans
      (counts.trans (by ring1))).symm

/-- Independent refinements with the same actual endpoint rays and derived lift have equal scanner cut counts. -/
theorem crossings_eq_of_turn_eq {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first last leftVertices) (right : Refinement positive first last rightVertices)
    (same : left.turn = right.turn) : left.crossings = right.crossings := by
  have branches := left.branch_eq.symm.trans
    ((congrArg (Lifted.compose (Lifted.positiveTurn positive first)) same).trans right.branch_eq)
  have counts := Lifted.compose_left_cancel (Lifted.positiveTurn positive last)
    (Lifted.integerTurns positive left.crossings) (Lifted.integerTurns positive right.crossings) branches
  exact congrArg Lifted.winding counts

/-- Joining coordinate refinements adopts both literal stored words in order. -/
theorem points_append {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices) :
    (left.append right).points = left.points ++ right.points :=
  congrArg₂ (fun left right : List Canonical => left ++ right) left.points_eq.symm right.points_eq.symm

/-- Reversal adopts the actual reversed original whole coordinate word. -/
theorem points_reverse {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    original.reverse.points = Polygon.Chain.reversedTargets (point first) original.points :=
  congrArg (Polygon.Chain.reversedTargets (point first)) original.points_eq.symm

/-- Joined refinements retain the composed independently compared displacements of both original pieces. -/
theorem turn_append {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices) :
    (left.append right).turn = Lifted.compose left.turn right.turn := rfl

/-- A whole refinement reversal reads the independently justified inverse original displacement. -/
theorem turn_reverse {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : original.reverse.turn = original.turn.inverse := rfl

/-- Endpoint transport preserves the same literal original coordinate word. -/
theorem points_cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) :
    (original.cast first_eq last_eq).points = original.points := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport preserves the same independently compared displacement. -/
theorem turn_cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) :
    (original.cast first_eq last_eq).turn = original.turn := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport retains the same independent scanner cuts. -/
theorem crossings_cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) :
    (original.cast first_eq last_eq).crossings = original.crossings := by
  cases first_eq
  cases last_eq
  rfl

/-- Joining actual coordinate pieces adds their retained independent scanner cuts. -/
theorem crossings_append {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices) :
    (left.append right).crossings = left.crossings + right.crossings := rfl

/-- Reversing the actual whole coordinate word negates its same retained scanner cuts. -/
theorem crossings_reverse {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : original.reverse.crossings = -original.crossings := rfl

/-- The actual original coordinate word followed by its literal reversal has independently scanned raw zero. -/
theorem retrace_raw {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    Basic.chainRaw coordinatePolynomial (point first) (original.append original.reverse).points = 0 := by
  have reading := (original.append original.reverse).raw_eq
  exact reading.trans (by
    change vertexQuarterPhase coordinatePolynomial (point first) -
      vertexQuarterPhase coordinatePolynomial (point first) + 4 * (original.crossings + -original.crossings) = 0
    ring1)

/-- The actual original refinement's terminal ray is the product of its original source and whole scanned turn. -/
theorem terminal_direction {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    last = Direction.multiply positive first original.turn.direction := by
  have actual := congrArg Lifted.direction original.branch_eq
  change Direction.multiply positive first original.turn.direction = Direction.multiply positive last Direction.one
    at actual
  exact (actual.trans (Direction.multiply_one positive last)).symm

set_option genInjectivity false in
/-- A supplied signed turn is realized by the same retained original refinement and its actual endpoint and word.

This is an exact dependent structure over the existing refinement owner. The
original terminal ray and coordinate word are retained as data; its complete
scanned turn, including integer winding, is proved against the supplied turn.
-/
structure TurnPath (positive : 0 < parameter) (base : Direction parameter) (turn : Lifted parameter) where
  /-- The same retained original endpoint ray. -/
  terminal : Direction parameter
  /-- The same retained original coordinate word. -/
  points : List Canonical
  /-- The original refinement, preserving all its actual segment, append and reversal caches. -/
  original : Refinement positive base terminal points
  /-- The same original refinement supplies the actual signed turn, rather than just its endpoint direction. -/
  turn_eq : original.turn = turn

namespace TurnPath

variable {base : Direction parameter} {turn : Lifted parameter}

/-- The actual endpoint follows the original signed turn's projected direction. -/
theorem terminal_eq (actual : TurnPath positive base turn) :
    actual.terminal = Direction.multiply positive base turn.direction :=
  actual.original.terminal_direction.trans (congrArg (Direction.multiply positive base)
    (congrArg Lifted.direction actual.turn_eq))

/-- The original included-ray path's independent cut count equals the retained complete signed turn winding. -/
theorem crossings_eq (actual : TurnPath positive (Direction.one : Direction parameter) turn) :
    actual.original.crossings = turn.winding := by
  have reading := actual.original.branch_eq
  rewrite [actual.turn_eq] at reading
  have counts := congrArg Lifted.winding reading
  change 0 + turn.winding + Direction.carry positive Direction.one turn.direction =
    0 + actual.original.crossings + Direction.carry positive actual.terminal Direction.one at counts
  rewrite [Direction.carry_one_left, Direction.carry_one_right] at counts
  exact ((by ring1 : turn.winding = 0 + turn.winding + 0).trans
    (counts.trans (by ring1))).symm

/-- The original included-ray path retains endpoint cut phases and factor four beside its complete signed winding. -/
theorem raw_eq (actual : TurnPath positive (Direction.one : Direction parameter) turn) :
    Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction parameter)) actual.points =
      vertexQuarterPhase coordinatePolynomial (point actual.terminal) -
        vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction parameter)) + 4 * turn.winding := by
  have reading := actual.original.raw_eq
  rewrite [actual.original.points_eq, actual.crossings_eq] at reading
  exact reading

/-- Adopt the same original positive realization, materializing its coordinate word only once. -/
def ofOriginal {Item : Type} {turns : Item → Lifted parameter} {entries : List Item}
    (realization : Realization positive turns base entries) :
    TurnPath positive base (Lifted.sum positive turns entries) :=
  let vertices := realization.points
  let actual : Refinement positive base realization.terminal vertices := .forward realization vertices rfl
  ⟨realization.terminal, vertices, actual, realization.chain_turn⟩

/-- Transport only the original source and signed-turn indices, returning the same retained tuple. -/
def cast {otherBase : Direction parameter} {otherTurn : Lifted parameter}
    (base_eq : base = otherBase) (turn_eq : turn = otherTurn) (actual : TurnPath positive base turn) :
    TurnPath positive otherBase otherTurn := by
  cases base_eq
  cases turn_eq
  exact actual

/-- Join the original actual words at their same retained endpoint, preserving both original refinements. -/
def append {lastTurn : Lifted parameter} (first : TurnPath positive base turn)
    (last : TurnPath positive first.terminal lastTurn) : TurnPath positive base (Lifted.compose turn lastTurn) :=
  let vertices := first.points ++ last.points
  let actual : Refinement positive base last.terminal vertices := .joined first.original last.original vertices rfl
  ⟨last.terminal, vertices, actual, congrArg₂ Lifted.compose first.turn_eq last.turn_eq⟩

/-- Reverse the original actual word and its cached complete turn without scanning a replacement path. -/
def reverse (actual : TurnPath positive base turn) : TurnPath positive actual.terminal turn.inverse :=
  let vertices := Polygon.Chain.reversedTargets (point base) actual.points
  let reversed : Refinement positive actual.terminal base vertices := .reversed actual.original vertices rfl
  ⟨base, vertices, reversed, congrArg Lifted.inverse actual.turn_eq⟩

/-- The original retained realization supplies the same stored coordinate word after tuple adoption. -/
theorem points_ofOriginal {Item : Type} {turns : Item → Lifted parameter} {entries : List Item}
    (actual : Realization positive turns base entries) : (ofOriginal actual).points = actual.points :=
  (rfl : (ofOriginal actual).points = actual.points).trans (Eq.refl actual.points)

/-- Exact endpoint and turn-index transport returns the same retained coordinate word. -/
theorem points_cast {otherBase : Direction parameter} {otherTurn : Lifted parameter}
    (base_eq : base = otherBase) (turn_eq : turn = otherTurn) (actual : TurnPath positive base turn) :
    (actual.cast base_eq turn_eq).points = actual.points := by
  cases base_eq
  cases turn_eq
  rfl

/-- Joining two actual retained paths reads their original coordinate words in the same order. -/
theorem points_append {lastTurn : Lifted parameter} (first : TurnPath positive base turn)
    (last : TurnPath positive first.terminal lastTurn) :
    (first.append last).points = first.points ++ last.points :=
  (rfl : (first.append last).points = first.points ++ last.points).trans (Eq.refl _)

/-- Reversal reads the original retained word reversed from its actual included initial ray. -/
theorem points_reverse (actual : TurnPath positive base turn) :
    actual.reverse.points = Polygon.Chain.reversedTargets (point base) actual.points :=
  (rfl : actual.reverse.points = Polygon.Chain.reversedTargets (point base) actual.points).trans (Eq.refl _)

/-- Construct the actual two-quarter reference path for one positive opposite-ray half unit. -/
private def half (positive : 0 < parameter) (base : Direction parameter) :
    TurnPath positive base (Lifted.halfTurn positive) :=
  let entries := Arc.steps positive (Direction.one.opposite : Direction parameter)
  let realization := Realization.ofTurns positive id base entries
    (Arc.steps_admitted positive Direction.one.opposite)
  cast rfl (Arc.steps_turn positive Direction.one.opposite) (ofOriginal realization)

/-- Construct consecutive actual positive half-unit references at their retained endpoint rays. -/
private def naturalHalves (positive : 0 < parameter) (base : Direction parameter) :
    (count : Nat) → TurnPath positive base (Lifted.naturalMultiple (Lifted.halfTurn positive) count)
  | 0 => ⟨base, [], .empty base, rfl⟩
  | count + 1 =>
      let first := half positive base
      let last := naturalHalves positive first.terminal count
      cast rfl (Lifted.compose_comm _ _) (append first last)

/-- Construct actual signed half-unit words from original positive quarter scans and genuine cached reversal.

The signed count is the supplied local half-unit convention. It selects a
finite actual reference independently of Euler. Positive words join original
two-quarter pieces; negative words choose their genuine initial ray and
reverse the same retained positive word, preserving every occurrence.
-/
def halfMultiple (positive : 0 < parameter) (base : Direction parameter) (count : Int) :
    TurnPath positive base (Lifted.multiple (Lifted.halfTurn positive) count) :=
  match count with
  | .ofNat count => naturalHalves positive base count
  | .negSucc count =>
      let turn := Lifted.naturalMultiple (Lifted.halfTurn positive) (count + 1)
      let source := Direction.multiply positive base turn.direction.conjugate
      let original := naturalHalves positive source (count + 1)
      have terminal : original.terminal = base := original.terminal_eq.trans (by
        change Direction.multiply positive (Direction.multiply positive base turn.direction.conjugate)
          turn.direction = base
        rewrite [Direction.multiply_assoc, Direction.conjugate_multiply, Direction.multiply_one]
        rfl)
      cast terminal rfl original.reverse

end TurnPath

/-- Bounded occurrence positions stay indexed by the same original refinement and child caches.

Forward positions belong to the supplied original realization. Backward
positions belong to its retained reversal's original chain. Joins retain
the two original position families; reversal changes their order and sign
without replacing their comparisons or any nominal polynomial edge.
-/
abbrev Position : {first last : Direction parameter} → {vertices : List Canonical} →
    Refinement positive first last vertices → Type
  | _, _, _, .empty _ => Fin 0
  | _, _, _, .forward (entries := entries) _ _ _ => Fin entries.length
  | _, _, _, .backward original _ _ => Fin original.points.length
  | _, _, _, .joined left right _ _ => Sum left.Position right.Position
  | _, _, _, .reversed original _ _ => original.Position

/-- Original reversal provenance identifies the same retained positive segment's edge cache. -/
theorem backward_edge_eq {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) (cachedReverse : Reversed original)
    (original_eq : cachedReverse.original = original.chain) (index : Fin original.points.length) :
    Gaussian.Path.Segment.segment coordinatePolynomial
      (cachedReverse.original.sourceIndex index) (cachedReverse.original.targetIndex index) =
        original.edge ⟨index.val, original.points_length ▸ index.isLt⟩ := by
  have retained := congrArg (fun chain : Chain coordinatePolynomial parameter positive (point base) original.points =>
    Gaussian.Path.Segment.segment coordinatePolynomial (chain.sourceIndex index) (chain.targetIndex index)) original_eq
  exact retained.trans (original.edge_eq_chain index).symm

/-- Read the same retained positive realization's original edge cache for a signed occurrence.

Forward and backward leaves read their supplied original Segment.edge.
The backward comparison separately retains its supplied reversal and chain;
its proved provenance transports only the original polynomial-edge index.
-/
@[expose] def edgeIndex {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : original.Position → PolynomialEdge :=
  match original with
  | .empty _ => fun index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | .forward retained _ _ => fun index => retained.edge index
  | .backward retained _ _ => fun index =>
      retained.edge ⟨index.val, retained.points_length ▸ index.isLt⟩
  | .joined left right _ _ => fun index =>
      match (index : Sum left.Position right.Position) with
      | .inl code => left.edgeIndex code
      | .inr code => right.edgeIndex code
  | .reversed retained _ _ => fun index => retained.edgeIndex index

/-- Read the exact original comparison cache of one signed refinement occurrence.

All original edge and endpoint indices remain in its dependent type. The
backward case reads its retained original Chain step directly; no chain,
segment, comparison or normalization factory is replayed.
-/
@[expose] def comparison {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : (index : original.Position) →
      Comparison (original.edgeIndex index) parameter :=
  match original with
  | .empty _ => fun index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | .forward retained _ _ => fun index => retained.comparison index
  | .backward retained cachedReverse original_eq => fun index =>
      (cachedReverse.original.step index).cast (backward_edge_eq retained cachedReverse original_eq index)
  | .joined left right _ _ => fun index =>
      match (index : Sum left.Position right.Position) with
      | .inl code => left.comparison code
      | .inr code => right.comparison code
  | .reversed retained _ _ => fun index => retained.comparison index

/-- An occurrence's traversal orientation follows its actual retained append and reversal constructors. -/
@[expose] def orientation {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : original.Position → Bool :=
  match original with
  | .empty _ => fun index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | .forward _ _ _ => fun _ => true
  | .backward _ _ _ => fun _ => false
  | .joined left right _ _ => fun index =>
      match (index : Sum left.Position right.Position) with
      | .inl code => left.orientation code
      | .inr code => right.orientation code
  | .reversed retained _ _ => fun index => !(retained.orientation index)

/-- Enumerate the retained original comparison occurrences in their actual signed traversal order.

Forward and backward leaves count their same stored spine once. A join
preserves both child orders, while each actual reversal reverses the
original occurrence order and retains the original comparison pointers.
-/
@[expose] def positions : {first last : Direction parameter} → {vertices : List Canonical} →
    (original : Refinement positive first last vertices) → List original.Position
  | _, _, _, .empty _ => []
  | _, _, _, .forward original _ _ => original.positions
  | _, _, _, .backward _ cachedReverse _ => cachedReverse.original.positions.reverse
  | _, _, _, .joined left right _ _ => left.positions.map Sum.inl ++ right.positions.map Sum.inr
  | _, _, _, .reversed original _ _ => original.positions.reverse

/-- Transport a position along exact endpoint equalities. -/
def castPosition {first last otherFirst otherLast : Direction parameter}
    {positive : 0 < parameter} {vertices : List Canonical}
    (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices)
    (index : original.Position) : (original.cast first_eq last_eq).Position := by
  cases first_eq
  cases last_eq
  exact index

/-- Endpoint transport preserves the original indexed edge. -/
theorem castPosition_edge {first last otherFirst otherLast : Direction parameter}
    {positive : 0 < parameter} {vertices : List Canonical} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) (index : original.Position) :
    (original.cast first_eq last_eq).edgeIndex (castPosition first_eq last_eq original index) =
      original.edgeIndex index := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport preserves the original comparison. -/
theorem castPosition_comparison {first last otherFirst otherLast : Direction parameter}
    {positive : 0 < parameter} {vertices : List Canonical} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) (index : original.Position) :
    HEq ((original.cast first_eq last_eq).comparison (castPosition first_eq last_eq original index))
      (original.comparison index) := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport preserves the original orientation. -/
theorem castPosition_orientation {first last otherFirst otherLast : Direction parameter}
    {positive : 0 < parameter} {vertices : List Canonical} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) (index : original.Position) :
    (original.cast first_eq last_eq).orientation (castPosition first_eq last_eq original index) =
      original.orientation index := by
  cases first_eq
  cases last_eq
  rfl

/-- Endpoint transport preserves the original occurrence order. -/
theorem castPosition_order {first last otherFirst otherLast : Direction parameter}
    {positive : 0 < parameter} {vertices : List Canonical} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (original : Refinement positive first last vertices) :
    (original.cast first_eq last_eq).positions =
      original.positions.map (castPosition first_eq last_eq original) := by
  cases first_eq
  cases last_eq
  have each (items : List original.Position) :
      items = items.map (castPosition rfl rfl original) := by
    induction items with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  exact each original.positions

/-- Signed occurrence projection preserves the exact original displayed edge multiplicity. -/
theorem positions_length {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) : original.positions.length = vertices.length := by
  induction original with
  | empty _ => rfl
  | @forward Item turns base entries retained vertices vertices_eq =>
    exact retained.positions_length.trans (retained.points_length.symm.trans (congrArg List.length vertices_eq).symm)
  | @backward Item turns base entries retained cachedReverse original_eq =>
    have counted := (Purelib.Data.List.Reverse.length_reverse cachedReverse.original.positions).trans
      cachedReverse.original.positions_length
    have displayed := (congrArg List.length cachedReverse.targets_eq).trans
      (Polygon.Chain.length_reversedTargets (point base) retained.points)
    exact counted.trans displayed.symm
  | @joined first middle last leftVertices rightVertices left right vertices vertices_eq left_eq right_eq =>
    have left_count := (Purelib.Data.List.Map.length_map
      (fun index : left.Position => (Sum.inl index : Sum left.Position right.Position)) left.positions).trans left_eq
    have right_count := (Purelib.Data.List.Map.length_map
      (fun index : right.Position => (Sum.inr index : Sum left.Position right.Position)) right.positions).trans right_eq
    have counted := (Purelib.Data.List.Append.length_append
      (left.positions.map Sum.inl) (right.positions.map Sum.inr)).trans (congrArg₂ Nat.add left_count right_count)
    have displayed := (congrArg List.length vertices_eq).trans
      (Purelib.Data.List.Append.length_append leftVertices rightVertices)
    exact counted.trans displayed.symm
  | @reversed first last originalVertices retained vertices vertices_eq retained_eq =>
    exact (Purelib.Data.List.Reverse.length_reverse retained.positions).trans (retained_eq.trans
      ((Polygon.Chain.length_reversedTargets (point first) originalVertices).symm.trans
        (congrArg List.length vertices_eq).symm))

/-- Read one actual retained comparison's complete turn with its original occurrence orientation. -/
@[expose] def turnAt {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) (index : original.Position) : Lifted parameter :=
  if original.orientation index then (original.comparison index).traversal.turn
  else (original.comparison index).traversal.turn.inverse

/-- Read one retained original comparison's signed cut count in its actual traversal orientation. -/
@[expose] def crossingsAt {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) (index : original.Position) : Int :=
  if original.orientation index then (original.comparison index).traversal.crossings
  else -(original.comparison index).traversal.crossings

/-- A backward occurrence reads the inverse complete turn of its same retained original chain comparison. -/
theorem turnAt_backward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) (cachedReverse : Reversed original)
    (original_eq : cachedReverse.original = original.chain) (index : Fin original.points.length) :
    (Refinement.backward original cachedReverse original_eq).turnAt index =
      (cachedReverse.original.step index).traversal.turn.inverse :=
  congrArg Lifted.inverse ((cachedReverse.original.step index).cast_turn
    (backward_edge_eq original cachedReverse original_eq index))

/-- Actual reversal negates one retained occurrence's complete lifted displacement. -/
theorem turnAt_reversed {first last : Direction parameter} {originalVertices : List Canonical}
    (original : Refinement positive first last originalVertices) (vertices : List Canonical)
    (vertices_eq : vertices = Polygon.Chain.reversedTargets (point first) originalVertices)
    (index : original.Position) :
    (Refinement.reversed original vertices vertices_eq).turnAt index = (original.turnAt index).inverse := by
  change (if !(original.orientation index) then (original.comparison index).traversal.turn
    else (original.comparison index).traversal.turn.inverse) =
      (if original.orientation index then (original.comparison index).traversal.turn
        else (original.comparison index).traversal.turn.inverse).inverse
  cases selected : original.orientation index
  · exact (Lifted.inverse_inverse (original.comparison index).traversal.turn).symm
  · rfl

/-- The signed bounded occurrence bank reads the original refinement's complete scanned turn.

The original forward comparisons, supplied cached whole-chain reversals
and exact append/reverse order determine the sum. No desired full-turn or
integer normalization is supplied to this readback.
-/
theorem turn_eq_sum {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    original.turn = Lifted.sum positive original.turnAt original.positions := by
  induction original with
  | empty _ => rfl
  | @forward Item turns base entries retained vertices vertices_eq =>
    exact retained.chain_turn.trans retained.comparison_sum.symm
  | @backward Item turns base entries retained cachedReverse original_eq =>
    have compared := cachedReverse.original.turn_eq_sum
    have opposite := congrArg Lifted.inverse compared
    have each := Lifted.sum_congr positive cachedReverse.original.positions
      (fun index => (cachedReverse.original.step index).traversal.turn.inverse)
      (fun index => (Refinement.backward retained cachedReverse original_eq).turnAt index)
      (fun index _ => (turnAt_backward retained cachedReverse original_eq index).symm)
    exact cachedReverse.turn_eq.trans (opposite.trans
      ((Lifted.inverse_sum positive (fun index => (cachedReverse.original.step index).traversal.turn)
        cachedReverse.original.positions).trans (each.trans
          (Lifted.sum_reverse positive
            (fun index => (Refinement.backward retained cachedReverse original_eq).turnAt index)
              cachedReverse.original.positions).symm)))
  | joined left right vertices vertices_eq left_eq right_eq =>
    change Lifted.compose left.turn right.turn = Lifted.sum positive _
      (left.positions.map Sum.inl ++ right.positions.map Sum.inr)
    rewrite [Lifted.sum_append, Lifted.sum_map, Lifted.sum_map]
    exact congrArg₂ Lifted.compose left_eq right_eq
  | @reversed first last originalVertices retained vertices vertices_eq retained_eq =>
    have opposite := congrArg Lifted.inverse retained_eq
    have each := Lifted.sum_congr positive retained.positions
      (fun index => (retained.turnAt index).inverse)
      (fun index => (Refinement.reversed retained vertices vertices_eq).turnAt index)
      (fun index _ => (turnAt_reversed retained vertices vertices_eq index).symm)
    exact opposite.trans ((Lifted.inverse_sum positive retained.turnAt retained.positions).trans
      (each.trans (Lifted.sum_reverse positive
        (fun index => (Refinement.reversed retained vertices vertices_eq).turnAt index)
          retained.positions).symm))

/-- The actual signed occurrence sum retains both endpoint lifts and the independent original cut count. -/
theorem branch_sum {first last : Direction parameter} {vertices : List Canonical}
    (original : Refinement positive first last vertices) :
    Lifted.compose (Lifted.positiveTurn positive first)
      (Lifted.sum positive original.turnAt original.positions) =
        Lifted.compose (Lifted.positiveTurn positive last) (Lifted.integerTurns positive original.crossings) :=
  (congrArg (Lifted.compose (Lifted.positiveTurn positive first)) original.turn_eq_sum.symm).trans original.branch_eq

/-- Adopt a supplied exact joined point word while retaining both original coordinate refinements.

The list is supplied as an actual cache with its complete append equation.
This adopter reads no point word and performs no list concatenation.
-/
@[expose] def appendOfPoints {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
    (points : List Canonical) (points_eq : points = leftVertices ++ rightVertices) :
    Refinement positive first last points := .joined left right points points_eq

/-- Supplied-point adoption preserves both original complete scanned turns. -/
theorem appendOfPoints_turn {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
    (points : List Canonical) (points_eq : points = leftVertices ++ rightVertices) :
    (appendOfPoints left right points points_eq).turn = Lifted.compose left.turn right.turn := by
  dsimp only [appendOfPoints, turn]

/-- A dependent coordinate step retains its exact original point word and independently scanned refinement. -/
abbrev Step {Alpha : Type _} (directions : Alpha → Direction parameter) (first last : Alpha) :=
  Σ' vertices : List Canonical, Refinement positive (directions first) (directions last) vertices

/-- Join the same retained dependent coordinate steps using a supplied terminal-ray cache.

The original path, ordered rows and exact terminal equation remain indices.
Each supplied refinement and tail is read once. The terminal ray is passed
through recursion, so no terminal traversal or scanner is replayed.
-/
def chainTo {Alpha : Type _} (directions : Alpha → Direction parameter) {Included : Alpha → Prop}
    (terminal : Direction parameter) :
    {first : Alpha} → {vertices : List Alpha} →
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices) →
    directions path.terminal = terminal →
      Σ' points : List Canonical, Refinement positive (directions first) terminal points
  | first, _, .nil _ _, terminal_eq =>
      ⟨[], (Refinement.empty (directions first)).cast rfl terminal_eq⟩
  | _, _, .cons actual tail, terminal_eq =>
      let retained := chainTo directions terminal tail terminal_eq
      let points := actual.1 ++ retained.1
      ⟨points, appendOfPoints actual.2 retained.2 points rfl⟩
termination_by structural _ _ path _ => path

/-- Joining dependent coordinate rows retains every actual point occurrence in its original row order. -/
theorem chainTo_points {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} (terminal : Direction parameter) {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices)
    (terminal_eq : directions path.terminal = terminal) :
    (chainTo directions terminal path terminal_eq).1 =
      (path.readSteps (fun row => row.1)).flatten := by
  induction path with
  | nil => rfl
  | cons actual tail retained =>
      dsimp only [chainTo, Purelib.Data.List.Path.readSteps, List.flatten_cons]
      exact congrArg (List.append actual.1) (retained terminal_eq)

/-- The complete joined coordinate turn is derived from the actual independently scanned row turns. -/
theorem chainTo_turn {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} (terminal : Direction parameter) {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices)
    (terminal_eq : directions path.terminal = terminal) :
    (chainTo directions terminal path terminal_eq).2.turn =
      Lifted.sum positive id (path.readSteps (fun row => row.2.turn)) := by
  induction path with
  | nil first _ => exact turn_cast rfl terminal_eq (Refinement.empty (directions first))
  | cons actual tail retained =>
      dsimp only [chainTo, Purelib.Data.List.Path.readSteps, Lifted.sum]
      exact (appendOfPoints_turn actual.2 (chainTo directions terminal tail terminal_eq).2 _ rfl).trans
        (congrArg (Lifted.compose actual.2.turn) (retained terminal_eq))

/-- Join a retained coordinate path after reading its actual terminal ray once. -/
def chain {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices) :
    Step (positive := positive) directions first path.terminal :=
  let terminal := directions path.terminal
  chainTo directions terminal path rfl

/-- The whole coordinate path retains its same ordered independently scanned row turns. -/
theorem chain_turn {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices) :
    (chain directions path).2.turn = Lifted.sum positive id (path.readSteps (fun row => row.2.turn)) := by
  dsimp only [chain]
  exact chainTo_turn directions _ path rfl

/-- Two independent paths at the same actual endpoint rays differ by their own computed integer cut difference.

Both supplied refinements keep their original comparisons, arbitrary full
circuits and cut conventions. Their genuine branch equations derive the
complete lift relation, without a proposed turn or winding equality.
-/
theorem turn_difference {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first last leftVertices) (right : Refinement positive first last rightVertices) :
    left.turn = Lifted.compose right.turn (Lifted.integerTurns positive (left.crossings - right.crossings)) := by
  apply Lifted.compose_left_cancel (Lifted.positiveTurn positive first)
  have count : right.crossings + (left.crossings - right.crossings) = left.crossings := by ring1
  rewrite [← Lifted.compose_assoc, right.branch_eq, Lifted.compose_assoc, Lifted.integerTurns_compose, count]
  exact left.branch_eq

/-- The same two actual endpoint phases cancel in the difference of their original normalized raw-four readings. -/
theorem raw_difference {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first last leftVertices) (right : Refinement positive first last rightVertices) :
    Basic.chainRaw coordinatePolynomial (point first) left.points -
      Basic.chainRaw coordinatePolynomial (point first) right.points = 4 * (left.crossings - right.crossings) := by
  rewrite [left.raw_eq, right.raw_eq]
  ring1

end Refinement

end Purelib.Geometry.Rational.Polygon.Turning.Realization

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

/-- Adopting an original realization retains its complete scanner cut count without reducing the closed word. -/
theorem crossings_ofOriginal {parameter : Rational} {positive : 0 < parameter} {Item : Type}
    {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) :
    (ofOriginal original).crossings = original.chain.crossings := rfl

/-- Joining the same dependent coordinate rows adds their retained independent signed scan counts.

The original path and every supplied row remain fixed. Structural
recursion reads the same tail and original refinement at each occurrence;
no scanner, coordinate word or proposed total count is supplied.
-/
theorem chainTo_crossings {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} (terminal : Direction parameter) {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices)
    (terminal_eq : directions path.terminal = terminal) :
    (chainTo directions terminal path terminal_eq).2.crossings =
      (path.readSteps (fun row => row.2.crossings)).foldr Int.add 0 := by
  induction path with
  | nil first _ => exact crossings_cast rfl terminal_eq (Refinement.empty (directions first))
  | cons actual tail retained =>
    dsimp only [chainTo, Purelib.Data.List.Path.readSteps, List.foldr_cons, appendOfPoints, crossings]
    exact congrArg (Int.add actual.2.crossings) (retained terminal_eq)

/-- The same whole dependent coordinate path reads exactly its ordered original signed scan-count sum. -/
theorem chain_crossings {Alpha : Type _} (directions : Alpha → Direction parameter)
    {Included : Alpha → Prop} {first : Alpha} {vertices : List Alpha}
    (path : Purelib.Data.List.Path (Step (positive := positive) directions) Included first vertices) :
    (chain directions path).2.crossings = (path.readSteps (fun row => row.2.crossings)).foldr Int.add 0 := by
  dsimp only [chain]
  exact chainTo_crossings directions _ path rfl

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
