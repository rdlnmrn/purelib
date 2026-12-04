module

public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Joining two original rational-curve reductions

The two existing reduction owners remain indices. Their actual original
quotient-curve endpoints meet, and the composed signed turn and sum of the
two original raw Cauchy readings are computed once and retained.

The generic retained list-path owner has no curve-specific differential,
domain, comparison or endpoint contract. This two-arc certificate adds that
cross-owner meeting and the two computed readouts while adopting both original
reductions. It asserts a differential/geometric reduction, with no analytic
integral interpretation.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

variable {firstCurve secondCurve : RationalCurve}
variable {firstStart firstStop secondStart secondStop parameter : Rational}
variable {firstPrepared : Prepared firstCurve firstStart firstStop}
variable {secondPrepared : Prepared secondCurve secondStart secondStop}
variable {firstExpression secondExpression : Ascending.Rational.Basic.RationalPolynomial}

set_option genInjectivity false in
/-- Two original curve reductions with a proved actual endpoint meeting and cached composed turn and raw reading.

The original curve, expression, derivative, path and comparison owners remain
in the two reduction indices. The original actual endpoint meeting is proved
before computing either readout; no candidate winding is supplied.
-/
structure Join (first : Reduction firstPrepared firstExpression parameter)
    (second : Reduction secondPrepared secondExpression parameter) where
  /-- The actual first quotient-curve endpoint is the actual second quotient-curve source. -/
  meeting : firstCurve.point first.1.interval.upper = secondCurve.point second.1.interval.lower
  /-- The retained computed signed geometric displacement of those two original arcs. -/
  turn : Turn.Lifted parameter
  /-- This turn composes those same two original retained geometric readings. -/
  turn_eq : turn = Turn.Lifted.compose first.turn second.turn
  /-- The retained sum of the two original raw Cauchy-index readings. -/
  raw : Int
  /-- This reading is computed from those same original polynomial edges. -/
  raw_eq : raw = firstPrepared.edge.doubledWinding + secondPrepared.edge.doubledWinding

constructive_injectivity Join

namespace Join

variable {first : Reduction firstPrepared firstExpression parameter}
variable {second : Reduction secondPrepared secondExpression parameter}

/-- Adopt the proved actual original endpoint meeting and compute the composed turn and original raw sum once. -/
@[expose] def ofMeeting (first : Reduction firstPrepared firstExpression parameter)
    (second : Reduction secondPrepared secondExpression parameter)
    (meeting : firstCurve.point first.1.interval.upper = secondCurve.point second.1.interval.lower) :
    Join first second :=
  let turn := Turn.Lifted.compose first.turn second.turn
  let raw := firstPrepared.edge.doubledWinding + secondPrepared.edge.doubledWinding
  ⟨meeting, turn, rfl, raw, rfl⟩

/-- Read the sum of the two same retained whole-path cut-crossing caches. -/
@[expose] def crossings (_joined : Join first second) : Int :=
  first.1.traversal.crossings + second.1.traversal.crossings

/-- The proved actual curve meeting identifies the two same original cached middle directions. -/
theorem middle_direction (joined : Join first second) :
    first.1.traversal.terminal.direction = second.1.traversal.initial.direction := by
  have points : firstPrepared.position parameter first.1.interval.upper =
      secondPrepared.position parameter second.1.interval.lower :=
    Pair.ext (congrArg Gaussian.Basic.re joined.meeting) (congrArg Gaussian.Basic.im joined.meeting)
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value first.terminal_direction_eq).trans
    ((congrArg Turn.Direction.normalizedPair points).trans
      (congrArg Turn.Direction.value second.initial_direction_eq).symm)

/-- The two original middle polynomial endpoint phases agree despite their different original denominator scales. -/
theorem middle_phase (joined : Join first second) :
    Turn.Path.Winding.quarterPhase firstPrepared.edge firstPrepared.edge.stop =
      Turn.Path.Winding.quarterPhase secondPrepared.edge secondPrepared.edge.start := by
  have phases := first.1.traversal.terminal.quarterPhase_eq_of_direction_eq
    second.1.traversal.initial joined.middle_direction
  rewrite [first.1.stop_eq, second.1.start_eq] at phases
  exact phases

/-- The cached original raw sum telescopes its actual middle phases and retains the outer phases and factor four. -/
theorem raw_telescope (joined : Join first second) :
    joined.raw = Turn.Path.Winding.quarterPhase secondPrepared.edge secondPrepared.edge.stop -
      Turn.Path.Winding.quarterPhase firstPrepared.edge firstPrepared.edge.start + 4 * joined.crossings := by
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  rewrite [joined.raw_eq, firstRaw, secondRaw, joined.middle_phase]
  dsimp only [crossings]
  omega0

/-- The same cached composed turn reads its actual outer endpoint lifts and both original signed crossing caches.

The displacement winding need not equal the whole-path crossing sum on an
open path. The relative endpoint lift and integer crossing term are retained
separately, with the original positive-real cut convention.
-/
theorem turn_readback (joined : Join first second) :
    joined.turn = Turn.Lifted.compose
      (Turn.Lifted.compose (Turn.Lifted.positiveTurn first.1.traversal.positive
        first.1.traversal.initial.direction).inverse
        (Turn.Lifted.positiveTurn second.1.traversal.positive second.1.traversal.terminal.direction))
      (Turn.Lifted.integerTurns first.1.traversal.positive joined.crossings) := by
  rewrite [joined.turn_eq]
  dsimp only [Reduction.turn, Turn.Path.Traversal.turn]
  rewrite [joined.middle_direction, Turn.Lifted.compose_interchange, Turn.Lifted.integerTurns_compose,
    Turn.Lifted.displacement_compose]
  rfl

/-- Actual closing quotient-curve endpoints give the same two original outer direction caches. -/
theorem endpoint_direction_of_closed (_joined : Join first second)
    (closed : secondCurve.point second.1.interval.upper = firstCurve.point first.1.interval.lower) :
    second.1.traversal.terminal.direction = first.1.traversal.initial.direction := by
  have points : secondPrepared.position parameter second.1.interval.upper =
      firstPrepared.position parameter first.1.interval.lower :=
    Pair.ext (congrArg Gaussian.Basic.re closed) (congrArg Gaussian.Basic.im closed)
  apply Turn.Direction.ext
  exact (congrArg Turn.Direction.value second.terminal_direction_eq).trans
    ((congrArg Turn.Direction.normalizedPair points).trans
      (congrArg Turn.Direction.value first.initial_direction_eq).symm)

/-- Actual closure makes the cached original joined displacement its independently computed number of full turns. -/
theorem turn_of_closed (joined : Join first second)
    (closed : secondCurve.point second.1.interval.upper = firstCurve.point first.1.interval.lower) :
    joined.turn = Turn.Lifted.integerTurns first.1.traversal.positive joined.crossings := by
  rewrite [joined.turn_readback, joined.endpoint_direction_of_closed closed,
    Turn.Lifted.inverse_compose, Turn.Lifted.zero_compose]
  rfl

/-- A closed actual original two-arc curve has cached raw reading four times its actual signed displacement winding. -/
theorem closed_raw_eq_four_mul (joined : Join first second)
    (closed : secondCurve.point second.1.interval.upper = firstCurve.point first.1.interval.lower) :
    joined.raw = 4 * joined.turn.winding := by
  have phases := second.1.traversal.terminal.quarterPhase_eq_of_direction_eq
    first.1.traversal.initial (joined.endpoint_direction_of_closed closed)
  rewrite [second.1.stop_eq, first.1.start_eq] at phases
  rewrite [joined.raw_telescope, phases, joined.turn_of_closed closed]
  change _ = 4 * joined.crossings
  omega0

/-- Reversing both same original edge programs negates the same cached original raw sum. -/
theorem reversed_raw (joined : Join first second) :
    secondPrepared.edge.reverse.doubledWinding + firstPrepared.edge.reverse.doubledWinding = -joined.raw := by
  rewrite [secondPrepared.edge.doubledWinding_reverse, firstPrepared.edge.doubledWinding_reverse, joined.raw_eq]
  omega0

/-- Reversed original comparison views in opposite arc order read the inverse of the same cached composed turn.

Both existing reversal views adopt their original forward comparisons and
normalization caches. Neither original polynomial path is re-scanned.
-/
theorem reversed_turn (joined : Join first second) :
    Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison second.1).turn
      (Turn.Path.Winding.Reversal.ofComparison first.1).turn = joined.turn.inverse := by
  change Turn.Lifted.compose second.turn.inverse first.turn.inverse = _
  rewrite [joined.turn_eq, Turn.Lifted.inverse_compose_eq, Turn.Lifted.compose_comm]
  rfl

end Join

end Purelib.RationalFunctions.Curve.RationalCurve.Turning
