module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Polynomial.Winding.Polygon.Normalized
public import Purelib.Data.List.Path
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Actual lifted turning of original polygon paths

Every retained edge is the original polynomial composed with its original
affine source and target. Its whole-path comparison retains zero exclusion
and normalization caches. The actual lifted edge displacements compose in
their order; the raw polygon index has the same open endpoint correction
and equals four times the complete signed winding after closing the path.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.List.OfFn.Basic (ofFn_succ map_ofFn)

/-- Read the original polynomial value as a pair in its retained turning parameter. -/
@[expose] def vertexValue (polynomial : CoefficientPolynomial) (parameter : Rational) (point : Canonical) :
    Pair Rational parameter := ⟨(polynomial.eval point).re, (polynomial.eval point).im⟩

/-- Normalize an actual nonzero original polynomial vertex value in its original turning parameter. -/
@[expose] def vertexDirection (polynomial : CoefficientPolynomial) (parameter : Rational) (point : Canonical)
    (nonzero : vertexValue polynomial parameter point ≠ 0) : Direction parameter :=
  Direction.ofPair (vertexValue polynomial parameter point) nonzero

/-- The exact original affine-edge comparison type retains its polynomial, endpoint owners and turning parameter. -/
@[expose] def EdgeComparison (polynomial : CoefficientPolynomial) (parameter : Rational) (start finish : Canonical) :
    Type := Comparison (Gaussian.Path.Segment.segment polynomial start finish) parameter

/-- Nonvanishing of one original polynomial vertex retains its original point and turning parameter. -/
@[expose] def VertexNonzero (polynomial : CoefficientPolynomial) (parameter : Rational) (point : Canonical) : Prop :=
  vertexValue polynomial parameter point ≠ 0

/-- Decide original vertex nonvanishing using the original two executable rational coordinates. -/
instance vertexNonzeroDecidable (polynomial : CoefficientPolynomial) (parameter : Rational) (point : Canonical) :
    Decidable (VertexNonzero polynomial parameter point) :=
  inferInstanceAs (Decidable (vertexValue polynomial parameter point ≠ 0))

/-- The original affine segment has its original source polynomial value at parameter zero. -/
theorem segment_value_zero (polynomial : CoefficientPolynomial) (parameter : Rational) (start finish : Canonical) :
    Path.value (Gaussian.Path.Segment.segment polynomial start finish) parameter 0 =
      vertexValue polynomial parameter start := by
  apply Pair.ext
  · change (Components.pathReal polynomial start (finish - start)).eval 0 =
      (polynomial.eval start).re
    rewrite [Components.eval_pathReal, Affine.Segment.line_segment_zero]
    rfl
  · change (Components.pathImag polynomial start (finish - start)).eval 0 =
      (polynomial.eval start).im
    rewrite [Components.eval_pathImag, Affine.Segment.line_segment_zero]
    rfl

/-- The original affine segment has its original target polynomial value at parameter one. -/
theorem segment_value_one (polynomial : CoefficientPolynomial) (parameter : Rational) (start finish : Canonical) :
    Path.value (Gaussian.Path.Segment.segment polynomial start finish) parameter 1 =
      vertexValue polynomial parameter finish := by
  apply Pair.ext
  · change (Components.pathReal polynomial start (finish - start)).eval 1 =
      (polynomial.eval finish).re
    rewrite [Components.eval_pathReal, Affine.Segment.line_segment_one]
    rfl
  · change (Components.pathImag polynomial start (finish - start)).eval 1 =
      (polynomial.eval finish).im
    rewrite [Components.eval_pathImag, Affine.Segment.line_segment_one]
    rfl

/-- Read an original polynomial vertex's phase at the included positive-real cut. -/
@[expose] def vertexQuarterPhase (polynomial : CoefficientPolynomial) (point : Canonical) : Int :=
  Cut.quarterPhase (Sign.ofCoordinate (polynomial.eval point).re) (Sign.ofCoordinate (polynomial.eval point).im)

/-- The compared segment retains its exact original source phase. -/
theorem segment_phase_zero (polynomial : CoefficientPolynomial) (start finish : Canonical) :
    Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial start finish) 0 =
      vertexQuarterPhase polynomial start := by
  have source := segment_value_zero polynomial (1 : Rational) start finish
  exact congrArg₂ (fun real imaginary : Rational =>
    Cut.quarterPhase (Sign.ofCoordinate real) (Sign.ofCoordinate imaginary))
    (congrArg Pair.re source) (congrArg Pair.im source)

/-- The compared segment retains its exact original target phase. -/
theorem segment_phase_one (polynomial : CoefficientPolynomial) (start finish : Canonical) :
    Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial start finish) 1 =
      vertexQuarterPhase polynomial finish := by
  have target := segment_value_one polynomial (1 : Rational) start finish
  exact congrArg₂ (fun real imaginary : Rational =>
    Cut.quarterPhase (Sign.ofCoordinate real) (Sign.ofCoordinate imaginary))
    (congrArg Pair.re target) (congrArg Pair.im target)

/-- An original ordered polygon chain retaining each genuine whole-edge comparison and its actual terminal source.

The empty case requires a nonzero original source value. Each successor
retains the original affine edge owner and continues at its actual target;
it supplies no candidate complete-turn count or assumed normalization.
-/
@[expose] def Chain (polynomial : CoefficientPolynomial) (parameter : Rational) (_positive : 0 < parameter) :
    Canonical → List Canonical → Type :=
  Purelib.Data.List.Path (EdgeComparison polynomial parameter) (VertexNonzero polynomial parameter)

namespace Chain

/-- The retained whole first edge, or the empty source certificate, excludes a zero original source value. -/
theorem initialNonzero {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    vertexValue polynomial parameter start ≠ 0 := by
  cases chain with
  | nil _ nonzero => exact nonzero
  | @cons start finish remaining edge tail =>
      have original := Path.value_ne_zero edge.traversal.cover parameter
        ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, edge.interval.valid⟩
      have source := (congrArg
        (Path.value (Gaussian.Path.Segment.segment polynomial start finish) parameter) edge.start_eq).trans
        (segment_value_zero polynomial parameter start finish)
      intro zero
      exact original (source.trans zero)

/-- The original ordered chain retains a nonzero actual terminal polynomial value. -/
theorem terminalNonzero {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    vertexValue polynomial parameter (Polygon.Chain.terminal start vertices) ≠ 0 := by
  induction chain with
  | nil start nonzero => exact nonzero
  | cons edge tail tailIH => exact tailIH

/-- Sum the actual whole-edge cut crossings over the same retained ordered original chain. -/
@[expose] def crossings {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical}
    (chain : Chain polynomial parameter positive start vertices) : Int :=
  match chain with
  | .nil _ _ => 0
  | .cons edge tail => edge.traversal.crossings + (crossings (positive := positive) tail)

/-- Compose the actual cached signed lifted edge displacements in their original path order. -/
@[expose] def turn {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Lifted parameter :=
  match chain with
  | .nil _ _ => Lifted.zero positive
  | .cons edge tail => Lifted.compose edge.traversal.turn (turn (positive := positive) tail)

/-- Concatenate actual compared chains at the original terminal source, retaining every supplied edge cache. -/
@[expose] def append {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices remaining : List Canonical}
    (first : Chain polynomial parameter positive start vertices)
    (second : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining) :
    Chain polynomial parameter positive start (vertices ++ remaining) :=
  match first with
  | .nil _ _ => second
  | .cons edge tail => .cons edge (append (positive := positive) tail second)

/-- Original-chain concatenation adds the independently computed whole-path crossing sums. -/
theorem crossings_append {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices remaining : List Canonical}
    (first : Chain polynomial parameter positive start vertices)
    (second : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining) :
    (append first second).crossings = first.crossings + second.crossings := by
  induction first with
  | nil start nonzero =>
      dsimp only [append, crossings]
      exact (Purelib.Data.Int.Arithmetic.zero_add _).symm
  | cons edge tail tailIH =>
      dsimp only [append, crossings]
      exact (congrArg (fun count => edge.traversal.crossings + count) (tailIH second)).trans
        (Purelib.Data.Int.Arithmetic.add_assoc _ _ _).symm

/-- Original-chain concatenation composes the actual cached lifted displacements. -/
theorem turn_append {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices remaining : List Canonical}
    (first : Chain polynomial parameter positive start vertices)
    (second : Chain polynomial parameter positive (Polygon.Chain.terminal start vertices) remaining) :
    (append first second).turn = Lifted.compose first.turn second.turn := by
  induction first with
  | nil start nonzero =>
      exact (Lifted.zero_compose positive second.turn).symm
  | cons edge tail tailIH =>
      dsimp only [append, turn]
      exact (congrArg (Lifted.compose edge.traversal.turn) (tailIH second)).trans
        (Lifted.compose_assoc _ _ _).symm

/-- The original polygon raw index retains its independent crossings and original open endpoint phases. -/
theorem raw_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Winding.Polygon.Basic.chainRaw polynomial start vertices =
      vertexQuarterPhase polynomial (Polygon.Chain.terminal start vertices) - vertexQuarterPhase polynomial start +
        4 * chain.crossings := by
  induction chain with
  | nil start nonzero =>
      dsimp only [Winding.Polygon.Basic.chainRaw, Polygon.Chain.terminal, crossings]
      ring1
  | @cons start finish remaining edge tail tailIH =>
      have edgeRaw := edge.raw_eq
      change (Gaussian.Path.Segment.segment polynomial start finish).doubledWinding =
        Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial start finish) 1 -
          Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial start finish) 0 +
            4 * edge.traversal.crossings at edgeRaw
      rewrite [segment_phase_zero, segment_phase_one] at edgeRaw
      dsimp only [Winding.Polygon.Basic.chainRaw, Polygon.Chain.terminal, crossings]
      calc
        _ = (vertexQuarterPhase polynomial finish - vertexQuarterPhase polynomial start +
              4 * edge.traversal.crossings) +
            (vertexQuarterPhase polynomial (Polygon.Chain.terminal finish remaining) -
              vertexQuarterPhase polynomial finish + 4 * (crossings (positive := positive) tail)) :=
          congrArg₂ (fun first second : Int => first + second) edgeRaw tailIH
        _ = _ := by ring1

/-- The retained initial sample is the canonical direction of the same original segment source value. -/
theorem edge_initial_direction {polynomial : CoefficientPolynomial} {parameter : Rational} {start finish : Canonical}
    (edge : Comparison (Gaussian.Path.Segment.segment polynomial start finish) parameter)
    (nonzero : vertexValue polynomial parameter start ≠ 0) :
    edge.traversal.initial.direction = vertexDirection polynomial parameter start nonzero := by
  apply Direction.ext
  have normalized := congrArg Direction.value edge.traversal.initial.direction_eq
  have original := (congrArg
    (Path.value (Gaussian.Path.Segment.segment polynomial start finish) parameter) edge.start_eq).trans
    (segment_value_zero polynomial parameter start finish)
  exact normalized.symm.trans (congrArg Direction.normalizedPair original)

/-- The retained terminal sample is the canonical direction of the same original segment target value. -/
theorem edge_terminal_direction {polynomial : CoefficientPolynomial} {parameter : Rational} {start finish : Canonical}
    (edge : Comparison (Gaussian.Path.Segment.segment polynomial start finish) parameter)
    (nonzero : vertexValue polynomial parameter finish ≠ 0) :
    edge.traversal.terminal.direction = vertexDirection polynomial parameter finish nonzero := by
  apply Direction.ext
  have normalized := congrArg Direction.value edge.traversal.terminal.direction_eq
  have original := (congrArg
    (Path.value (Gaussian.Path.Segment.segment polynomial start finish) parameter) edge.stop_eq).trans
    (segment_value_one polynomial parameter start finish)
  exact normalized.symm.trans (congrArg Direction.normalizedPair original)

/-- The actual composed path turn carries its original source lift to its original terminal lift and crossings. -/
theorem lift_eq {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Lifted.compose (Lifted.positiveTurn positive
      (vertexDirection polynomial parameter start chain.initialNonzero)) chain.turn =
      Lifted.compose (Lifted.positiveTurn positive
        (vertexDirection polynomial parameter (Polygon.Chain.terminal start vertices) chain.terminalNonzero))
        (Lifted.integerTurns positive chain.crossings) := by
  induction chain with
  | nil start nonzero => rfl
  | @cons start finish remaining edge tail tailIH =>
      have head := edge.traversal.initial_compose_turn
      rewrite [edge_initial_direction edge
          (initialNonzero (positive := positive) (Purelib.Data.List.Path.cons edge tail)),
        edge_terminal_direction edge (initialNonzero (positive := positive) tail)] at head
      dsimp only [turn, crossings, Polygon.Chain.terminal]
      rewrite [← Lifted.compose_assoc, head, Lifted.compose_assoc,
        Lifted.compose_comm (Lifted.integerTurns positive edge.traversal.crossings) (turn (positive := positive) tail),
        ← Lifted.compose_assoc, tailIH, Lifted.compose_assoc,
        Lifted.integerTurns_compose]
      have counts : (crossings (positive := positive) tail) + edge.traversal.crossings =
          edge.traversal.crossings + (crossings (positive := positive) tail) := by omega0
      rewrite [counts]
      rfl

/-- Equal original polynomial endpoint values retain the complete signed lifted turn of the actual chain. -/
theorem turn_of_closed {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices)
    (closed : vertexValue polynomial parameter (Polygon.Chain.terminal start vertices) =
      vertexValue polynomial parameter start) :
    chain.turn = Lifted.integerTurns positive chain.crossings := by
  have endpoints : vertexDirection polynomial parameter (Polygon.Chain.terminal start vertices)
      chain.terminalNonzero = vertexDirection polynomial parameter start chain.initialNonzero := by
    apply Direction.ext
    exact congrArg Direction.normalizedPair closed
  have lifted := chain.lift_eq
  rewrite [endpoints] at lifted
  exact Lifted.compose_left_cancel _ _ _ lifted

/-- A chain closing at its same original point retains raw index four times its actual signed winding. -/
theorem raw_eq_four_mul_of_closed {polynomial : CoefficientPolynomial} {parameter : Rational}
    {positive : 0 < parameter} {start : Canonical} {vertices : List Canonical}
    (chain : Chain polynomial parameter positive start vertices)
    (closed : Polygon.Chain.terminal start vertices = start) :
    Winding.Polygon.Basic.chainRaw polynomial start vertices = 4 * chain.turn.winding := by
  have raw := chain.raw_eq
  rewrite [closed] at raw
  rewrite [chain.turn_of_closed (congrArg (vertexValue polynomial parameter) closed)]
  change Winding.Polygon.Basic.chainRaw polynomial start vertices = 4 * chain.crossings
  omega0

/-- The original explicitly closed polygon raw index equals four times the actual composed signed lifted winding. -/
theorem closed_raw_eq_four_mul {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {base : Canonical} {vertices : List Canonical}
    (chain : Chain polynomial parameter positive base (vertices ++ [base])) :
    Winding.Polygon.Basic.closedRaw polynomial base vertices = 4 * chain.turn.winding := by
  have terminal := Polygon.Chain.terminal_append_singleton base base vertices
  exact chain.raw_eq_four_mul_of_closed terminal

/-- Construct the original polygon's normalization certificate from its actual whole-path geometric lift. -/
@[expose] def normalized {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {base : Canonical} {vertices : List Canonical}
    (chain : Chain polynomial parameter positive base (vertices ++ [base])) :
    Winding.Polygon.Normalized polynomial base vertices :=
  ⟨chain.turn.winding, chain.closed_raw_eq_four_mul⟩

/-- The ordered bounded table reads the same original chain's retained complete edge displacements. -/
private theorem turn_table {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    Lifted.sum positive id (List.ofFn fun index : Fin vertices.length =>
      (chain.step index).traversal.turn) = chain.turn := by
  induction chain with
  | nil _ _ => rfl
  | cons edge tail retained =>
    rewrite [ofFn_succ]
    change Lifted.compose edge.traversal.turn
      (Lifted.sum positive id (List.ofFn fun index : Fin _ => (tail.step index).traversal.turn)) = _
    exact congrArg (Lifted.compose edge.traversal.turn) retained

/-- The same original chain's complete turn is the signed sum of its bounded retained comparison occurrences.

Every occurrence reads the stored original comparison through the dependent
Path.step reader. The ordered positions count each original target once;
no polynomial-edge or comparison factory is replayed by this reading.
-/
theorem turn_eq_sum {polynomial : CoefficientPolynomial} {parameter : Rational} {positive : 0 < parameter}
    {start : Canonical} {vertices : List Canonical} (chain : Chain polynomial parameter positive start vertices) :
    chain.turn = Lifted.sum positive (fun index => (chain.step index).traversal.turn) chain.positions := by
  have mapped := congrArg (Lifted.sum positive id)
    (map_ofFn (function := fun index : Fin vertices.length => index)
      (transform := fun index => (chain.step index).traversal.turn))
  have indexed := (Lifted.sum_map positive id (fun index => (chain.step index).traversal.turn)
    (List.ofFn fun index : Fin vertices.length => index)).symm.trans (mapped.trans chain.turn_table)
  exact indexed.symm.trans (congrArg (Lifted.sum positive (fun index => (chain.step index).traversal.turn))
    chain.positions_eq.symm)

end Chain

end Purelib.Geometry.Rational.Polygon.Turning
