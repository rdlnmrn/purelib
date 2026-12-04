module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Affine
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Tactic.Ring
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Integration.Partition.Interval.Chain
import Purelib.Tactic.QuotientFreeOmega

/-!
# Affine agreement of independently retained original path comparisons

The two comparisons retain their own actual scanner words and normalization
caches. Exact affine substitution of the original coordinate tables and
actual endpoint images imply equality of raw readings, endpoint phases,
geometric crossing counts and signed lifted displacements. Neither supplied
comparison is re-scanned and no candidate crossing count is an input.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Integration.Partition renaming Interval → EndpointInterval

/-- Affine substitution reads the same actual original polynomial pair at the mapped parameter. -/
theorem affine_value (edge : PolynomialEdge) (origin slope start stop parameter time : Rational) :
    value (edge.affine origin slope start stop) parameter time = value edge parameter (origin + slope * time) :=
  Pair.ext (edge.affine_real origin slope start stop time) (edge.affine_imaginary origin slope start stop time)

/-- The substituted endpoint retains the original positive-real-cut phase at its actual mapped parameter. -/
theorem affine_phase (edge : PolynomialEdge) (origin slope start stop time : Rational) :
    quarterPhase (edge.affine origin slope start stop) time = quarterPhase edge (origin + slope * time) := by
  dsimp only [quarterPhase]
  rewrite [edge.affine_real, edge.affine_imaginary]
  rfl

/-- A nonzero affine slope preserves the actual original raw Cauchy program at its actual mapped endpoints. -/
theorem affine_raw (edge : PolynomialEdge) (origin slope start stop : Rational) (nonzero : slope ≠ 0) :
    (edge.affine origin slope start stop).doubledWinding =
      (edge.restrict (origin + slope * start) (origin + slope * stop)).doubledWinding :=
  Affine.cauchyIndex2_affine edge.realPart edge.imagPart origin slope start stop nonzero

namespace Comparison

variable {edge : PolynomialEdge} {parameter origin slope start stop : Rational}

/-- The two independently retained comparisons have the same cached endpoint directions under actual affine
endpoint images. -/
theorem affine_directions (source : Comparison edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.initial.direction = source.traversal.initial.direction ∧
      target.traversal.terminal.direction = source.traversal.terminal.direction := by
  constructor
  · apply Sample.direction_eq_of_source_eq
    rewrite [target.start_eq, source.start_eq, affine_value]
    change value edge parameter (origin + slope * start) = value edge parameter edge.start
    exact congrArg (value edge parameter) initial
  · apply Sample.direction_eq_of_source_eq
    rewrite [target.stop_eq, source.stop_eq, affine_value]
    change value edge parameter (origin + slope * stop) = value edge parameter edge.stop
    exact congrArg (value edge parameter) terminal

/-- Actual affine endpoint images identify both original raw Cauchy readings without changing their normalization. -/
theorem affine_raw_eq (_source : Comparison edge parameter)
    (_target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    (edge.affine origin slope start stop).doubledWinding = edge.doubledWinding := by
  rewrite [affine_raw edge origin slope start stop nonzero, initial, terminal]
  rfl

/-- The two independent whole-path geometric crossing caches agree through the same original affine path and cut
phases. -/
theorem affine_crossings (source : Comparison edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.crossings = source.traversal.crossings := by
  have sourceRaw := source.raw_eq
  have targetRaw := target.raw_eq
  change (edge.affine origin slope start stop).doubledWinding =
    quarterPhase (edge.affine origin slope start stop) stop -
      quarterPhase (edge.affine origin slope start stop) start + 4 * target.traversal.crossings at targetRaw
  rewrite [source.affine_raw_eq target nonzero initial terminal, affine_phase, affine_phase, initial, terminal]
    at targetRaw
  omega0

/-- Two independently certified views of the same affine original path have the same actual signed lifted
displacement. -/
theorem affine_turn_eq (source : Comparison edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.turn = source.traversal.turn := by
  have directions := source.affine_directions target initial terminal
  dsimp only [Traversal.turn]
  rewrite [directions.1, directions.2, source.affine_crossings target nonzero initial terminal]
  rfl

/-- Original raw restrictions and their actual endpoint phases telescope over the supplied scalar chain. -/
private theorem chain_crossings {Item : Type u} (edge : PolynomialEdge)
    (intervals : Item → EndpointInterval) (crossings : Item → Int)
    (reading : ∀ item, (edge.restrict (intervals item).start (intervals item).finish).doubledWinding =
      quarterPhase edge (intervals item).finish - quarterPhase edge (intervals item).start + 4 * crossings item)
    (items : List Item) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (items.map intervals)) (initial : Int) :
    4 * (items.map crossings).foldl Int.add initial =
      (edge.restrict start finish).doubledWinding - quarterPhase edge finish + quarterPhase edge start +
        4 * initial := by
  induction items generalizing start initial with
  | nil =>
      cases chain
      have stationary := edge.doubledWinding_restrict_add finish finish finish
      change 4 * initial = _
      omega0
  | cons item remaining retained =>
      change EndpointInterval.Chain start finish (intervals item :: remaining.map intervals) at chain
      generalize actual : intervals item = interval at chain
      cases interval with
      | mk first middle =>
          cases chain with
          | cons rest =>
              have current := reading item
              rewrite [actual] at current
              change (edge.restrict start middle).doubledWinding =
                quarterPhase edge middle - quarterPhase edge start + 4 * crossings item at current
              have later := retained middle rest (initial + crossings item)
              have combined := edge.doubledWinding_restrict_add start middle finish
              change 4 * (remaining.map crossings).foldl Int.add (initial + crossings item) = _
              omega0

/-- The same ordered endpoint chain transports retained samples through actual path turns and crossing folds. -/
private theorem chain_endpoints {Item : Type u} (positive : 0 < parameter)
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (intervals : Item → EndpointInterval) (position : Rational → Pair Rational parameter)
    (initialValues : ∀ item, value (edges item) parameter (comparisons item).interval.lower =
      position (intervals item).start)
    (terminalValues : ∀ item, value (edges item) parameter (comparisons item).interval.upper =
      position (intervals item).finish)
    (items : List Item) (start finish : Rational)
    (chain : EndpointInterval.Chain start finish (items.map intervals))
    {firstEdge lastEdge : PolynomialEdge} {firstTime lastTime : Rational}
    (first : Sample firstEdge parameter firstTime) (last : Sample lastEdge parameter lastTime)
    (firstValue : value firstEdge parameter firstTime = position start)
    (lastValue : value lastEdge parameter lastTime = position finish) :
    Lifted.compose (Lifted.positiveTurn positive first.direction)
      (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items) =
    Lifted.compose (Lifted.positiveTurn positive last.direction)
      (Lifted.sum positive
        (fun item => Lifted.integerTurns positive (comparisons item).traversal.crossings) items) := by
  induction items generalizing start firstEdge firstTime with
  | nil =>
      cases chain
      have same := Sample.direction_eq_of_source_eq first last (firstValue.trans lastValue.symm)
      change Lifted.compose (Lifted.positiveTurn positive first.direction) (Lifted.zero positive) =
        Lifted.compose (Lifted.positiveTurn positive last.direction) (Lifted.zero positive)
      rewrite [same]
      rfl
  | cons item remaining retained =>
      change EndpointInterval.Chain start finish (intervals item :: remaining.map intervals) at chain
      generalize actual : intervals item = interval at chain
      cases interval with
      | mk initial middle =>
          cases chain with
          | cons rest =>
              have initialRead := initialValues item
              have terminalRead := terminalValues item
              rewrite [actual] at initialRead terminalRead
              have same := Sample.direction_eq_of_source_eq first (comparisons item).traversal.initial
                (firstValue.trans initialRead.symm)
              have later := retained middle rest (comparisons item).traversal.terminal terminalRead
              change Lifted.compose (Lifted.positiveTurn positive first.direction)
                (Lifted.compose (comparisons item).traversal.turn
                  (Lifted.sum positive (fun item => (comparisons item).traversal.turn) remaining)) = _
              rewrite [← Lifted.compose_assoc, same, (comparisons item).traversal.initial_compose_turn,
                Lifted.compose_assoc,
                Lifted.compose_comm (Lifted.integerTurns positive (comparisons item).traversal.crossings),
                ← Lifted.compose_assoc, later, Lifted.compose_assoc,
                Lifted.compose_comm _ (Lifted.integerTurns positive (comparisons item).traversal.crossings)]
              rfl

/-- Actual affine value readbacks derive each original piece's raw endpoint and crossing identity.

Stationary pieces use their retained whole-cover constancy. Moving pieces
use finite normalized-table agreement, preserving both actual scans and
the original endpoint phases before any whole-word telescope.
-/
private theorem affine_piece_raw {Item : Type u} {edge : PolynomialEdge}
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (origins slopes : Item → Rational) (intervals : Item → EndpointInterval)
    (realized : ∀ item time, value (edges item) parameter time =
      value edge parameter (origins item + slopes item * time))
    (initial : ∀ item, origins item + slopes item * (edges item).start = (intervals item).start)
    (terminal : ∀ item, origins item + slopes item * (edges item).stop = (intervals item).finish)
    (item : Item) :
    (edge.restrict (intervals item).start (intervals item).finish).doubledWinding =
      quarterPhase edge (intervals item).finish - quarterPhase edge (intervals item).start +
        4 * (comparisons item).traversal.crossings := by
  let : Decidable (slopes item = 0) := inferInstance
  by_cases stationary : slopes item = 0
  · have same : (intervals item).finish = (intervals item).start := by
      have first := initial item
      have last := terminal item
      rewrite [stationary] at first last
      exact last.symm.trans ((by ring1 : origins item + 0 * (edges item).stop =
        origins item + 0 * (edges item).start).trans first)
    have constant (first last : Rational) :
        value (edges item) parameter first = value (edges item) parameter last := by
      have firstValue := realized item first
      have lastValue := realized item last
      have mapped : origins item + slopes item * first = origins item + slopes item * last := by
        rewrite [stationary]
        ring1
      exact firstValue.trans ((congrArg (value edge parameter) mapped).trans lastValue.symm)
    have count := (comparisons item).traversal.crossings_of_constant
      (fun first last _ _ => constant first last)
    have sameParameter := edge.doubledWinding_restrict_add (intervals item).start
      (intervals item).start (intervals item).start
    rewrite [same, count]
    omega0
  · let substituted := edge.affine (origins item) (slopes item) (edges item).start (edges item).stop
    have coordinates (time : Rational) :
        (edges item).realPart.eval time = substituted.realPart.eval time ∧
        (edges item).imagPart.eval time = substituted.imagPart.eval time := by
      have same := (realized item time).trans
        (affine_value edge (origins item) (slopes item) (edges item).start (edges item).stop parameter time).symm
      exact ⟨congrArg Pair.re same, congrArg Pair.im same⟩
    have raw := Basic.cauchyIndex2_eq_of_eval_eq (edges item).realPart (edges item).imagPart
      substituted.realPart substituted.imagPart (edges item).start (edges item).stop
      (fun time => (coordinates time).1) (fun time => (coordinates time).2)
    change (edges item).doubledWinding = substituted.doubledWinding at raw
    change (edges item).doubledWinding =
      (edge.affine (origins item) (slopes item) (edges item).start (edges item).stop).doubledWinding at raw
    rewrite [affine_raw edge _ _ _ _ stationary, initial item, terminal item] at raw
    have phase (time : Rational) : quarterPhase (edges item) time =
        quarterPhase edge (origins item + slopes item * time) := by
      have real := congrArg Pair.re (realized item time)
      have imaginary := congrArg Pair.im (realized item time)
      change (edges item).realPart.eval time = edge.realPart.eval (origins item + slopes item * time) at real
      change (edges item).imagPart.eval time = edge.imagPart.eval (origins item + slopes item * time) at imaginary
      dsimp only [quarterPhase]
      rewrite [real, imaginary]
      rfl
    have startPhase := (phase (edges item).start).trans (congrArg (quarterPhase edge) (initial item))
    have stopPhase := (phase (edges item).stop).trans (congrArg (quarterPhase edge) (terminal item))
    have actual := (comparisons item).raw_eq
    rewrite [raw, startPhase, stopPhase] at actual
    exact actual

/-- True affine polynomial substitutions over an original ordered chain derive the actual signed crossing fold.

Every piece retains its own coordinate tables, independent comparison and
endpoint normalizations. The true affine value readbacks and actual mapped endpoints bind it to
the same whole polynomial through its finite normalized tables. Raw Chasles and
the original factor-four endpoint convention derive the complete count.
-/
theorem crossings_sum_of_affine_restrictions {Item : Type u} {edge : PolynomialEdge}
    (whole : Comparison edge parameter) (items : List Item)
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (origins slopes : Item → Rational) (intervals : Item → EndpointInterval)
    (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (realized : ∀ item time, value (edges item) parameter time =
      value edge parameter (origins item + slopes item * time))
    (initial : ∀ item, origins item + slopes item * (edges item).start = (intervals item).start)
    (terminal : ∀ item, origins item + slopes item * (edges item).stop = (intervals item).finish) :
    (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 =
      whole.traversal.crossings := by
  have localReading := affine_piece_raw edges comparisons origins slopes intervals realized initial terminal
  have combined := chain_crossings edge intervals (fun item => (comparisons item).traversal.crossings)
    localReading items edge.start edge.stop chain 0
  have retained : edge.restrict edge.start edge.stop = edge := by cases edge; rfl
  rewrite [retained] at combined
  have actual := whole.raw_eq
  omega0

/-- An actual affine restriction word has the same complete lifted turn as its independently scanned whole path.

Signed slopes may reverse individual parameter occurrences. A stationary
substitution has zero actual scan by whole-path constancy. True mapped
endpoints form the supplied original chain, so raw-index
addition and retained sample agreement preserve winding, axis endpoints
and the included positive-real cut without constructing another scan.
-/
theorem sum_turns_eq_of_affine_restrictions {Item : Type u} {edge : PolynomialEdge}
    (whole : Comparison edge parameter) (items : List Item)
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (origins slopes : Item → Rational) (intervals : Item → EndpointInterval)
    (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (realized : ∀ item time, value (edges item) parameter time =
      value edge parameter (origins item + slopes item * time))
    (initial : ∀ item, origins item + slopes item * (edges item).start = (intervals item).start)
    (terminal : ∀ item, origins item + slopes item * (edges item).stop = (intervals item).finish) :
    Lifted.sum whole.traversal.positive (fun item => (comparisons item).traversal.turn) items =
      whole.traversal.turn := by
  have initialValues (item : Item) :
      value (edges item) parameter (comparisons item).interval.lower = value edge parameter (intervals item).start := by
    have actual := (realized item (edges item).start).trans (congrArg (value edge parameter) (initial item))
    exact (congrArg (value (edges item) parameter) (comparisons item).start_eq).trans actual
  have terminalValues (item : Item) :
      value (edges item) parameter (comparisons item).interval.upper =
        value edge parameter (intervals item).finish := by
    have actual := (realized item (edges item).stop).trans (congrArg (value edge parameter) (terminal item))
    exact (congrArg (value (edges item) parameter) (comparisons item).stop_eq).trans actual
  have action := chain_endpoints whole.traversal.positive edges comparisons intervals (value edge parameter)
    initialValues terminalValues items edge.start edge.stop chain whole.traversal.initial whole.traversal.terminal
    (congrArg (value edge parameter) whole.start_eq) (congrArg (value edge parameter) whole.stop_eq)
  have count := whole.crossings_sum_of_affine_restrictions items edges comparisons origins slopes intervals chain
    realized initial terminal
  rewrite [Lifted.sum_integerTurns, count] at action
  exact Lifted.compose_left_cancel _ _ _ (action.trans whole.traversal.initial_compose_turn.symm)

end Comparison

namespace Reversal

variable {edge : PolynomialEdge} {parameter origin slope start stop : Rational}

/-- An independently retained affine forward path adopts the actual cached directions of an original descending view. -/
theorem affine_directions (source : Reversal edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.initial.direction = source.initial ∧ target.traversal.terminal.direction = source.terminal := by
  constructor
  · apply Sample.direction_eq_of_source_eq target.traversal.initial source.original.traversal.terminal
    rewrite [target.start_eq, source.original.stop_eq, affine_value]
    change value edge parameter (origin + slope * start) = value edge parameter edge.start
    exact congrArg (value edge parameter) initial
  · apply Sample.direction_eq_of_source_eq target.traversal.terminal source.original.traversal.initial
    rewrite [target.stop_eq, source.original.start_eq, affine_value]
    change value edge parameter (origin + slope * stop) = value edge parameter edge.stop
    exact congrArg (value edge parameter) terminal

/-- Actual affine endpoint images preserve an original descending path's raw reading and original factor four. -/
theorem affine_raw_eq (_source : Reversal edge parameter)
    (_target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    (edge.affine origin slope start stop).doubledWinding = edge.doubledWinding := by
  rewrite [affine_raw edge origin slope start stop nonzero, initial, terminal]
  rfl

/-- An independently computed affine forward cover retains the original descending view's negative geometric
crossing cache. -/
theorem affine_crossings (source : Reversal edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.crossings = source.crossings := by
  have sourceRaw := source.raw_eq
  have targetRaw := target.raw_eq
  change (edge.affine origin slope start stop).doubledWinding =
    quarterPhase (edge.affine origin slope start stop) stop -
      quarterPhase (edge.affine origin slope start stop) start + 4 * target.traversal.crossings at targetRaw
  rewrite [source.affine_raw_eq target nonzero initial terminal, affine_phase, affine_phase, initial, terminal]
    at targetRaw
  omega0

/-- An independently certified affine forward path has the same actual signed displacement as its original
descending view. -/
theorem affine_turn_eq (source : Reversal edge parameter)
    (target : Comparison (edge.affine origin slope start stop) parameter) (nonzero : slope ≠ 0)
    (initial : origin + slope * start = edge.start) (terminal : origin + slope * stop = edge.stop) :
    target.traversal.turn = source.turn := by
  have directions := source.affine_directions target initial terminal
  apply Lifted.compose_left_cancel (Lifted.positiveTurn source.positive source.initial)
  have targetTurn := target.traversal.initial_compose_turn
  rewrite [directions.1, directions.2, source.affine_crossings target nonzero initial terminal] at targetTurn
  exact targetTurn.trans source.initial_compose_turn.symm

/-- Actual affine pieces telescope to the negative crossing count of the retained descending whole path.

Both endpoint normalization caches remain those of the original forward
comparison. The same raw-piece branches and finite Chasles proof handle
positive, negative and stationary piece slopes without another scan.
-/
theorem crossings_sum_of_affine_restrictions {Item : Type u} {edge : PolynomialEdge}
    (whole : Reversal edge parameter) (items : List Item)
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (origins slopes : Item → Rational) (intervals : Item → EndpointInterval)
    (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (realized : ∀ item time, value (edges item) parameter time =
      value edge parameter (origins item + slopes item * time))
    (initial : ∀ item, origins item + slopes item * (edges item).start = (intervals item).start)
    (terminal : ∀ item, origins item + slopes item * (edges item).stop = (intervals item).finish) :
    (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 =
      whole.crossings := by
  have localReading := Comparison.affine_piece_raw edges comparisons origins slopes intervals realized initial terminal
  have combined := Comparison.chain_crossings edge intervals (fun item => (comparisons item).traversal.crossings)
    localReading items edge.start edge.stop chain 0
  have retained : edge.restrict edge.start edge.stop = edge := by cases edge; rfl
  rewrite [retained] at combined
  have actual := whole.raw_eq
  omega0

/-- A signed affine word reads the complete turn of its retained descending original path.

Actual ordered endpoints and the same original forward samples establish
the lift action. The independently computed negative crossing correction
then retains full winding, cut phases and axis endpoints.
-/
theorem sum_turns_eq_of_affine_restrictions {Item : Type u} {edge : PolynomialEdge}
    (whole : Reversal edge parameter) (items : List Item)
    (edges : Item → PolynomialEdge) (comparisons : ∀ item, Comparison (edges item) parameter)
    (origins slopes : Item → Rational) (intervals : Item → EndpointInterval)
    (chain : EndpointInterval.Chain edge.start edge.stop (items.map intervals))
    (realized : ∀ item time, value (edges item) parameter time =
      value edge parameter (origins item + slopes item * time))
    (initial : ∀ item, origins item + slopes item * (edges item).start = (intervals item).start)
    (terminal : ∀ item, origins item + slopes item * (edges item).stop = (intervals item).finish) :
    Lifted.sum whole.positive (fun item => (comparisons item).traversal.turn) items =
      whole.turn := by
  have initialValues (item : Item) :
      value (edges item) parameter (comparisons item).interval.lower = value edge parameter (intervals item).start := by
    have actual := (realized item (edges item).start).trans (congrArg (value edge parameter) (initial item))
    exact (congrArg (value (edges item) parameter) (comparisons item).start_eq).trans actual
  have terminalValues (item : Item) :
      value (edges item) parameter (comparisons item).interval.upper =
        value edge parameter (intervals item).finish := by
    have actual := (realized item (edges item).stop).trans (congrArg (value edge parameter) (terminal item))
    exact (congrArg (value (edges item) parameter) (comparisons item).stop_eq).trans actual
  have action := Comparison.chain_endpoints whole.positive edges comparisons intervals (value edge parameter)
    initialValues terminalValues items edge.start edge.stop chain
    whole.original.traversal.terminal whole.original.traversal.initial
    (congrArg (value edge parameter) whole.original.stop_eq) (congrArg (value edge parameter) whole.original.start_eq)
  have count := whole.crossings_sum_of_affine_restrictions items edges comparisons origins slopes intervals chain
    realized initial terminal
  rewrite [Lifted.sum_integerTurns, count] at action
  exact Lifted.compose_left_cancel _ _ _ (action.trans whole.initial_compose_turn.symm)

end Reversal

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding
