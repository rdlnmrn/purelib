module
import Purelib.Tactic.Ring

import Purelib.Geometry.Rational.Polygon.Turning
public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Polygon.Turning.Reversal
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual coordinate paths realizing original positive turns

Every step retains its same original turn and one actual projected product.
The original affine coordinate segment receives independent whole-path
winding comparison. Ordered realizations keep the original entry list and
reuse those exact comparisons in the resulting original polygon chain.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Data.List.OfFn
open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational} {Item : Type}

/-- Read the same original normalized pair coordinates in the original polygon's rational point carrier. -/
@[expose] def point (direction : Direction parameter) : Canonical := ⟨direction.value.re, direction.value.im⟩

/-- The original coordinate polynomial reads those same original direction coordinates in their retained parameter. -/
theorem vertexValue_point (direction : Direction parameter) :
    vertexValue coordinatePolynomial parameter (point direction) = direction.value := by
  apply Pair.ext
  · change (coordinatePolynomial.eval (point direction)).re = direction.value.re
    rewrite [coordinatePolynomial_eval]
    rfl
  · change (coordinatePolynomial.eval (point direction)).im = direction.value.im
    rewrite [coordinatePolynomial_eval]
    rfl

/-- The same original normalized direction gives a nonzero original coordinate-polynomial vertex. -/
theorem point_nonzero (direction : Direction parameter) :
    VertexNonzero coordinatePolynomial parameter (point direction) := by
  change vertexValue coordinatePolynomial parameter (point direction) ≠ 0
  rewrite [vertexValue_point]
  exact direction.nonzero

/-- The original polygon vertex normalization adopts the same already normalized direction. -/
theorem vertexDirection_point (direction : Direction parameter)
    (nonzero : vertexValue coordinatePolynomial parameter (point direction) ≠ 0) :
    vertexDirection coordinatePolynomial parameter (point direction) nonzero = direction := by
  apply Direction.ext
  exact (congrArg Direction.normalizedPair (vertexValue_point direction)).trans
    (congrArg Direction.value (Direction.ofPair_value direction))

set_option genInjectivity false in
/-- One original positive turn realized by its actual affine ray segment and independently computed traversal. -/
structure Segment (base : Direction parameter) (turn : Lifted parameter) where
  /-- The same once-computed projected product. -/
  product : Direction parameter
  /-- The retained product comes from the original base and original supplied turn. -/
  product_eq : product = Direction.multiply turn.positive base turn.direction
  /-- The actual original affine coordinate segment, materialized once. -/
  edge : PolynomialEdge
  /-- This retained original edge has the same actual normalized endpoints. -/
  edge_eq : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point product)
  /-- The comparison adopts the same stored edge and retains its whole-path zero exclusion. -/
  comparison : Path.Winding.Comparison edge parameter
  /-- Its computed traversal is the same original signed turn. -/
  turn_eq : comparison.traversal.turn = turn

constructive_injectivity Segment

namespace Segment

/-- Adopt the same retained comparison at its original normalized endpoint presentation. -/
@[expose] def compared {base : Direction parameter} {turn : Lifted parameter} (segment : Segment base turn) :
    EdgeComparison coordinatePolynomial parameter (point base) (point segment.product) :=
  segment.comparison.cast segment.edge_eq

/-- The endpoint presentation transport keeps the same computed original traversal. -/
theorem compared_turn {base : Direction parameter} {turn : Lifted parameter} (segment : Segment base turn) :
    segment.compared.traversal.turn = turn :=
  (segment.comparison.cast_turn segment.edge_eq).trans segment.turn_eq

/-- Every original retained affine segment reads its two same cached direction endpoints at all source parameters. -/
private theorem value_affine {base : Direction parameter} {turn : Lifted parameter}
    (segment : Segment base turn) (time : Rational) :
    Path.value segment.edge parameter time =
      (⟨base.value.re + time * (segment.product.value.re - base.value.re),
        base.value.im + time * (segment.product.value.im - base.value.im)⟩ : Pair Rational parameter) := by
  apply Pair.ext
  · exact (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) segment.edge_eq).trans
      (Gaussian.Path.Segment.coordinate_real (point base) (point segment.product) time)
  · exact (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) segment.edge_eq).trans
      (Gaussian.Path.Segment.coordinate_imaginary (point base) (point segment.product) time)

/-- The stored original scanner's initial direction is the segment's actual supplied base. -/
theorem initial_direction {base : Direction parameter} {turn : Lifted parameter}
    (segment : Segment base turn) : segment.comparison.traversal.initial.direction = base := by
  have first := @Chain.edge_initial_direction coordinatePolynomial parameter
    (point base) (point segment.product) segment.compared (point_nonzero base)
  have normalized := first.trans (vertexDirection_point base (point_nonzero base))
  dsimp only [Segment.compared] at normalized
  exact (segment.comparison.cast_initial_direction segment.edge_eq).symm.trans normalized

/-- Construct the original affine ray segment for a zero-winding turn with positive imaginary direction. -/
@[expose] def ofTurn (base : Direction parameter) (turn : Lifted parameter) (winding : turn.winding = 0)
    (oriented : 0 < turn.direction.value.im) : Segment base turn :=
  let product := Direction.multiply turn.positive base turn.direction
  have crossPositive : 0 < Direction.cross base product := by
    have initial : 0 < Direction.cross (Direction.one : Direction parameter) turn.direction := by
      change 0 < 1 * turn.direction.value.im - 0 * turn.direction.value.re
      rewrite [Fraction.one_mul, Fraction.zero_mul]
      rewrite [Fraction.Arithmetic.sub_eq_add_neg_direct]
      change 0 < turn.direction.value.im + 0
      rewrite [Fraction.Field.add_comm _ 0, Fraction.Field.zero_add]
      exact oriented
    have moved := (Direction.cross_multiply_pos_iff turn.positive base Direction.one turn.direction).mpr initial
    rewrite [Direction.multiply_one] at moved
    exact moved
  let edge := Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point product)
  let coprime := Gaussian.Path.Segment.coordinate_coprime (point base) (point product) crossPositive.ne'
  let clearance := Bezout.certificateOfCoprime coprime ⟨0, 1, by decide⟩
  let comparison := Path.Winding.Comparison.scan edge turn.positive
    (by change (0 : Rational) < 1; decide) clearance
  { product := product
    product_eq := rfl
    edge := edge
    edge_eq := rfl
    comparison := comparison
    turn_eq := by
      have realized := Path.Winding.Comparison.turn_of_segment
        (point base) (point product) comparison crossPositive
      have initial := (Chain.edge_initial_direction comparison (point_nonzero base)).trans
        (vertexDirection_point base _)
      have terminal := (Chain.edge_terminal_direction comparison (point_nonzero product)).trans
        (vertexDirection_point product _)
      rewrite [initial, terminal] at realized
      apply realized.trans
      apply Lifted.ext
      · change Direction.multiply turn.positive base.conjugate product = turn.direction
        change Direction.multiply turn.positive base.conjugate
          (Direction.multiply turn.positive base turn.direction) = turn.direction
        rewrite [← Direction.multiply_assoc, Direction.conjugate_multiply, Direction.one_multiply]
        rfl
      · exact winding.symm }

end Segment

set_option genInjectivity false in
/-- An actual polygon realization retaining the original ordered turn entries and every cached projected step. -/
inductive Realization (positive : 0 < parameter) (turns : Item → Lifted parameter) :
    Direction parameter → List Item → Type
  /-- The empty realization retains the same original initial ray. -/
  | nil (base : Direction parameter) : Realization positive turns base []
  /-- One actual retained segment followed by the realization at its same cached product. -/
  | cons {base : Direction parameter} {entry : Item} {remaining : List Item}
      (segment : Segment base (turns entry))
      (tail : Realization positive turns segment.product remaining) :
      Realization positive turns base (entry :: remaining)

constructive_injectivity Realization

namespace Realization

/-- Construct the actual ordered polygon segments from the original list of admitted positive turns. -/
@[expose] def ofTurns (positive : 0 < parameter) (turns : Item → Lifted parameter) (base : Direction parameter)
    (entries : List Item)
    (admitted : ∀ entry ∈ entries, (turns entry).winding = 0 ∧ 0 < (turns entry).direction.value.im) :
    Realization positive turns base entries :=
  match entries with
  | [] => .nil base
  | head :: tail =>
      let turn := turns head
      let evidence := admitted head (List.Mem.head tail)
      let segment := Segment.ofTurn base turn evidence.1 evidence.2
      let retained := ofTurns positive turns segment.product tail
        (fun entry member => admitted entry (List.Mem.tail head member))
      .cons segment retained

/-- Read the actual target vertices from the same retained projected products in their original order. -/
@[expose] def points {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} → Realization positive turns base entries → List Canonical
  | _, _, .nil _ => []
  | _, _, .cons segment tail => point segment.product :: tail.points

/-- Adopt the same actual original segment comparisons in the original coordinate-polynomial polygon chain. -/
@[expose] def chain {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} → (realization : Realization positive turns base entries) →
      Chain coordinatePolynomial parameter positive (point base) realization.points
  | _, _, .nil base => .nil (point base) (point_nonzero base)
  | _, _, .cons segment tail => .cons segment.compared tail.chain

/-- The independently computed actual polygon traversal reads the same original ordered signed turn sum. -/
theorem chain_turn {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (realization : Realization positive turns base entries) :
    realization.chain.turn = Lifted.sum positive turns entries := by
  induction realization with
  | nil base => rfl
  | cons segment tail retained => exact congrArg₂ Lifted.compose segment.compared_turn retained

/-- Read the same final retained projected product of the original ordered realization. -/
@[expose] def terminal {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} → Realization positive turns base entries → Direction parameter
  | _, _, .nil base => base
  | _, _, .cons _ tail => tail.terminal

/-- The actual original polygon terminal point reads the same retained final projected product. -/
theorem terminal_point {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (realization : Realization positive turns base entries) :
    Polygon.Chain.terminal (point base) realization.points = point realization.terminal := by
  induction realization with
  | nil base => rfl
  | cons segment tail retained => exact retained

/-- The final retained ray is the projected product of the original base and full ordered signed sum. -/
theorem terminal_eq {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (realization : Realization positive turns base entries) :
    realization.terminal = Direction.multiply positive base (Lifted.sum positive turns entries).direction := by
  induction realization with
  | nil base => exact (Direction.multiply_one positive base).symm
  | @cons base entry remaining segment tail retained =>
      change tail.terminal = Direction.multiply positive base
        (Direction.multiply positive (turns entry).direction (Lifted.sum positive turns remaining).direction)
      exact retained.trans ((congrArg (fun ray =>
        Direction.multiply positive ray (Lifted.sum positive turns remaining).direction) segment.product_eq).trans
          (Direction.multiply_assoc positive base (turns entry).direction _))

/-- The actual first normalization cache reads the same original normalized base direction. -/
theorem chain_initial {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (realization : Realization positive turns base entries) :
    realization.chain.initialDirection = base :=
  realization.chain.initialDirection_eq.trans (vertexDirection_point base _)

/-- The actual final normalization cache reads the same original final projected product. -/
theorem chain_terminal {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (realization : Realization positive turns base entries) :
    realization.chain.terminalDirection = realization.terminal := by
  have valueEq := (congrArg (vertexValue coordinatePolynomial parameter) realization.terminal_point).trans
    (vertexValue_point realization.terminal)
  apply Direction.ext
  exact (congrArg Direction.value realization.chain.terminalDirection_eq).trans
    ((congrArg Direction.normalizedPair valueEq).trans
      (congrArg Direction.value (Direction.ofPair_value realization.terminal)))

/-- A realization based at the included initial ray has computed crossings equal to its original signed sum winding. -/
theorem crossings_eq {positive : 0 < parameter} {turns : Item → Lifted parameter} {entries : List Item}
    (realization : Realization positive turns Direction.one entries) :
    realization.chain.crossings = (Lifted.sum positive turns entries).winding := by
  have counts := congrArg Lifted.winding realization.chain.initial_compose_turn
  change 0 + realization.chain.turn.winding +
      Direction.carry positive realization.chain.initialDirection realization.chain.turn.direction =
    0 + realization.chain.crossings +
      Direction.carry positive realization.chain.terminalDirection Direction.one at counts
  rewrite [realization.chain_initial, Direction.carry_one_left, Direction.carry_one_right,
    realization.chain_turn] at counts
  omega0

/-- The actual independently scanned coordinate chain retains its initial positive-cut carry in the count.

The original full traversal and cached initial ray determine this equality.
It neither sets the initial branch to the included ray nor discards the
endpoint convention when comparing paths at different actual bases.
-/
theorem crossings_eq_carry {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries) :
    original.chain.crossings = original.chain.turn.winding +
      Direction.carry positive base original.chain.turn.direction := by
  have counts := congrArg Lifted.winding original.chain.initial_compose_turn
  change 0 + original.chain.turn.winding +
      Direction.carry positive original.chain.initialDirection original.chain.turn.direction =
    0 + original.chain.crossings + Direction.carry positive original.chain.terminalDirection Direction.one at counts
  rewrite [original.chain_initial, Direction.carry_one_right] at counts
  omega0

/-- The original polygon raw index retains its endpoint phases and four times the actual signed sum winding. -/
theorem raw_eq {positive : 0 < parameter} {turns : Item → Lifted parameter} {entries : List Item}
    (realization : Realization positive turns Direction.one entries) :
    Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction parameter))
      realization.points =
      vertexQuarterPhase coordinatePolynomial (Polygon.Chain.terminal (point (Direction.one : Direction parameter))
        realization.points) - vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction parameter)) +
          4 * (Lifted.sum positive turns entries).winding := by
  have raw := realization.chain.raw_eq
  rewrite [realization.crossings_eq] at raw
  exact raw

/-- Read one bounded original segment's actual stored polynomial edge.

The position belongs to the original entry word. Reading follows the same
realization spine and adopts the selected Segment.edge cache directly.
-/
@[expose] def edge {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → Fin entries.length → PolynomialEdge
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons segment _, ⟨0, _⟩ => segment.edge
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => edge tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the same independently retained comparison of one original segment.

Its original polynomial edge remains the dependent return-type index.
The reader returns the stored Segment.comparison without materializing a
coordinate-chain wrapper or recomputing its affine edge.
-/
@[expose] def comparison {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → (index : Fin entries.length) →
        Path.Winding.Comparison (original.edge index) parameter
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons segment _, ⟨0, _⟩ => segment.comparison
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => comparison tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read one complete retained segment together with its original initial direction.

The bounded position follows the same realized spine. Its initial ray is
the stored comparison sample; its equality to the original base transports
only the segment index, preserving every retained field.
-/
@[expose] def segment {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → (index : Fin entries.length) →
        (ray : Direction parameter) × Segment ray (turns (entries[index.val]'index.isLt))
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, ⟨0, _⟩ =>
      ⟨retained.comparison.traversal.initial.direction,
        Eq.ndrec (motive := fun ray => Segment ray _) retained retained.initial_direction.symm⟩
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => segment tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Base-index transport preserves the complete original segment's edge cache. -/
private theorem segment_transport_edge {first last : Direction parameter} {turn : Lifted parameter}
    (segment : Segment first turn) (same : first = last) :
    (Eq.ndrec (motive := fun ray => Segment ray turn) segment same).edge = segment.edge := by
  cases same
  rfl

/-- Base-index transport preserves the complete original independent comparison. -/
private theorem segment_transport_comparison {first last : Direction parameter} {turn : Lifted parameter}
    (segment : Segment first turn) (same : first = last) :
    HEq (Eq.ndrec (motive := fun ray => Segment ray turn) segment same).comparison segment.comparison := by
  cases same
  exact HEq.rfl

/-- The selected complete segment retains the same separately readable original edge. -/
theorem segment_edge {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → (index : Fin entries.length) →
        (original.segment index).2.edge = original.edge index
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, ⟨0, _⟩ => segment_transport_edge retained retained.initial_direction.symm
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => segment_edge tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The selected complete segment retains the same independently computed comparison payload. -/
theorem segment_comparison {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → (index : Fin entries.length) →
        HEq (original.segment index).2.comparison (original.comparison index)
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons retained _, ⟨0, _⟩ =>
      segment_transport_comparison retained retained.initial_direction.symm
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ =>
      segment_comparison tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Every retained original realized edge has its actual unit source parameters. -/
private theorem edge_parameters_proof {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) → (index : Fin entries.length) →
        (original.edge index).start = 0 ∧ (original.edge index).stop = 1
  | _, _, .nil _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons segment _, ⟨0, _⟩ => by
      change segment.edge.start = 0 ∧ segment.edge.stop = 1
      rewrite [segment.edge_eq]
      exact Gaussian.Path.Segment.coordinate_parameters (point _) (point segment.product)
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ =>
      edge_parameters_proof tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read both unit endpoints of the same supplied realized edge without rebuilding its segment or comparison. -/
theorem edge_parameters {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (index : Fin entries.length) : (original.edge index).start = 0 ∧ (original.edge index).stop = 1 :=
  edge_parameters_proof original index

/-- Count the actual original realization's retained segment spine. -/
@[expose] def length {positive : 0 < parameter} {turns : Item → Lifted parameter} :
    {base : Direction parameter} → {entries : List Item} → Realization positive turns base entries → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => length tail + 1

/-- The retained segment count equals the same original entry-word length. -/
theorem length_eq {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) : original.length = entries.length := by
  induction original with
  | nil _ => rfl
  | cons _ _ retained => exact congrArg (fun count : Nat => count + 1) retained

/-- Materialize ordered bounded positions from one count of the original segment spine.

The count remains outside the entry-producing function. Only its equality
certificate transports bounded indices; the original edges and comparisons
remain in their supplied realization.
-/
@[expose] def positions {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) : List (Fin entries.length) :=
  let count := original.length
  List.ofFn fun index : Fin count => ⟨index.val, original.length_eq ▸ index.isLt⟩

/-- The original ordered position bank retains each bounded entry index once. -/
theorem positions_eq {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) :
    original.positions = List.ofFn (fun index : Fin entries.length => index) := by
  have transport (first second : Nat) (same : first = second) :
      (List.ofFn fun index : Fin first => (⟨index.val, same ▸ index.isLt⟩ : Fin second)) =
        List.ofFn (fun index : Fin second => index) := by
    cases same
    rfl
  exact transport original.length entries.length original.length_eq

/-- The bounded position bank has the exact original entry multiplicity. -/
theorem positions_length {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) : original.positions.length =
      entries.length := Basic.length_ofFn.trans original.length_eq

/-- Reading an ordered full table of retained segment comparisons gives the original signed turn sum. -/
private theorem table_turns {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) :
    Lifted.sum positive id (List.ofFn fun index : Fin entries.length =>
      (original.comparison index).traversal.turn) = Lifted.sum positive turns entries := by
  induction original with
  | nil _ => rfl
  | cons segment tail retained =>
    rewrite [Basic.ofFn_succ]
    change Lifted.compose segment.comparison.traversal.turn
      (Lifted.sum positive id (List.ofFn fun index : Fin _ => (tail.comparison index).traversal.turn)) = _
    exact congrArg₂ Lifted.compose segment.turn_eq retained

/-- The same ordered bounded comparison bank reads the original realization's complete signed turn. -/
theorem comparison_sum {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) :
    Lifted.sum positive (fun index => (original.comparison index).traversal.turn) original.positions =
      Lifted.sum positive turns entries := by
  rewrite [original.positions_eq]
  have mapped := congrArg (Lifted.sum positive id)
    (Basic.map_ofFn (function := fun index : Fin entries.length => index)
      (transform := fun index => (original.comparison index).traversal.turn))
  exact (Lifted.sum_map positive id (fun index => (original.comparison index).traversal.turn)
    (List.ofFn fun index : Fin entries.length => index)).symm.trans (mapped.trans original.table_turns)

/-- The same ordered original comparison bank retains the actual coordinate chain's signed crossing sum.

Each cached segment comparison remains supplied by the original realized
spine. Structural recursion follows that exact order and transports only
the original edge-equality index; no segment or scanner is reconstructed.
-/
theorem comparison_crossings {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries) :
    (List.ofFn fun index : Fin entries.length => (original.comparison index).traversal.crossings).foldr Int.add 0 =
      original.chain.crossings := by
  induction original with
  | nil _ => rfl
  | cons segment tail retained =>
    rewrite [Basic.ofFn_succ]
    change segment.comparison.traversal.crossings +
      (List.ofFn fun index : Fin _ => (tail.comparison index).traversal.crossings).foldr Int.add 0 =
        segment.compared.traversal.crossings + tail.chain.crossings
    dsimp only [Segment.compared]
    rewrite [Path.Winding.Comparison.cast_crossings]
    exact congrArg (fun total : Int => segment.comparison.traversal.crossings + total) retained

/-- A normalization-preserving constant factor reads the same retained direction product without renormalization. -/
private theorem factor_value (positive : 0 < parameter) (factor direction : Direction parameter)
    (preserved : (factor.value * direction.value).l1Norm = 1) :
    (Direction.multiply positive factor direction).value = factor.value * direction.value := by
  change Pair.scale (factor.value * direction.value).l1Norm⁻¹ (factor.value * direction.value) = _
  rewrite [preserved, (by decide : (1 : Rational)⁻¹ = 1)]
  apply Pair.ext
  all_goals change 1 * _ = _
  all_goals ring1

/-- Two same-turn segments retain their full affine curve map under the actual normalization-preserving base action. -/
private theorem segment_value_of_multiply (positive : 0 < parameter) (factor : Direction parameter)
    (preserved : ∀ direction : Direction parameter, (factor.value * direction.value).l1Norm = 1)
    {firstBase lastBase : Direction parameter} {turn : Lifted parameter}
    (first : Segment firstBase turn) (last : Segment lastBase turn)
    (sameBase : lastBase = Direction.multiply positive factor firstBase) (time : Rational) :
    Path.value last.edge parameter time = factor.value * Path.value first.edge parameter time := by
  have product : last.product = Direction.multiply positive factor first.product :=
    last.product_eq.trans ((congrArg (fun base => Direction.multiply positive base turn.direction) sameBase).trans
      ((Direction.multiply_assoc positive factor firstBase turn.direction).trans
        (congrArg (Direction.multiply positive factor) first.product_eq.symm)))
  have initial := (congrArg Direction.value sameBase).trans (factor_value positive factor firstBase (preserved _))
  have terminal := (congrArg Direction.value product).trans
    (factor_value positive factor first.product (preserved _))
  rewrite [first.value_affine time, last.value_affine time]
  apply Pair.ext
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals rewrite [initial, terminal]
  all_goals dsimp only [Pair.mul_re, Pair.mul_im]
  all_goals ring1

/-- Same ordered retained realizations have the full constant-factor edge map from their true initial-ray action.

Every original segment keeps its own cached endpoints and independently
scanned comparison. The supplied algebraic factor preserves the L1 unit
normalization; structural recursion derives each full affine point map
from the same ordered turns. No curve, winding or source equality is an
input, and no realization or scanner is constructed.
-/
theorem edge_value_of_multiply {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (factor : Direction parameter)
    (preserved : ∀ direction : Direction parameter, (factor.value * direction.value).l1Norm = 1)
    {firstBase lastBase : Direction parameter} {entries : List Item}
    (first : Realization positive turns firstBase entries) (last : Realization positive turns lastBase entries)
    (sameBase : lastBase = Direction.multiply positive factor firstBase)
    (index : Fin entries.length) (time : Rational) :
    Path.value (last.edge index) parameter time = factor.value * Path.value (first.edge index) parameter time := by
  induction first generalizing lastBase with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | @cons firstBase item remaining firstSegment firstTail retained =>
    cases last with
    | cons lastSegment lastTail =>
      have product : lastSegment.product = Direction.multiply positive factor firstSegment.product :=
        lastSegment.product_eq.trans
          ((congrArg (fun base => Direction.multiply positive base (turns item).direction) sameBase).trans
            ((Direction.multiply_assoc positive factor firstBase (turns item).direction).trans
              (congrArg (Direction.multiply positive factor) firstSegment.product_eq.symm)))
      rcases index with ⟨index, bounded⟩
      cases index with
      | zero => exact segment_value_of_multiply positive factor preserved firstSegment lastSegment sameBase time
      | succ index => exact retained lastTail product ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

/-- The same retained affine segment starts at its genuine normalized base value. -/
private theorem segment_zero {base : Direction parameter} {turn : Lifted parameter}
    (segment : Segment base turn) : Path.value segment.edge parameter 0 = base.value := by
  rewrite [segment.value_affine]
  apply Pair.ext
  all_goals dsimp only
  all_goals ring1

/-- The same retained affine segment ends at its genuine normalized product value. -/
private theorem segment_one {base : Direction parameter} {turn : Lifted parameter}
    (segment : Segment base turn) : Path.value segment.edge parameter 1 = segment.product.value := by
  rewrite [segment.value_affine]
  apply Pair.ext
  all_goals dsimp only
  all_goals ring1

/-- Every selected original edge is affine between its same actual endpoint values.

The bounded position follows the retained realization spine. The formula
uses the original stored segment edge and its cached normalized endpoints;
no edge, comparison or endpoint observation is constructed.
-/
theorem edge_affine {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (index : Fin entries.length) (time : Rational) :
    Path.value (original.edge index) parameter time =
      let first := Path.value (original.edge index) parameter 0
      let last := Path.value (original.edge index) parameter 1
      (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ :
        Pair Rational parameter) := by
  induction original with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | cons segment tail retained =>
    rcases index with ⟨index, bounded⟩
    cases index with
    | zero =>
      change Path.value segment.edge parameter time =
        let first := Path.value segment.edge parameter 0
        let last := Path.value segment.edge parameter 1
        (⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ :
          Pair Rational parameter)
      rewrite [segment_zero, segment_one]
      exact segment.value_affine time
    | succ index => exact retained ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

/-- Positive original entry directions give positive endpoint determinants on the same selected affine edges.

The original segment's retained product equation transports the admitted
entry direction by its actual base ray. Structural selection preserves the
original edge and both endpoint normalization values at every position.
-/
theorem edge_cross_pos {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (admitted : ∀ entry ∈ entries, 0 < (turns entry).direction.value.im)
    (index : Fin entries.length) :
    0 < (Path.value (original.edge index) parameter 0).re *
        (Path.value (original.edge index) parameter 1).im -
      (Path.value (original.edge index) parameter 0).im *
        (Path.value (original.edge index) parameter 1).re := by
  induction original with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | @cons base entry remaining segment tail retained =>
    rcases index with ⟨index, bounded⟩
    cases index with
    | zero =>
      change 0 < (Path.value segment.edge parameter 0).re * (Path.value segment.edge parameter 1).im -
        (Path.value segment.edge parameter 0).im * (Path.value segment.edge parameter 1).re
      rewrite [segment_zero, segment_one]
      have initial : 0 < Direction.cross (Direction.one : Direction parameter) (turns entry).direction := by
        change 0 < 1 * (turns entry).direction.value.im - 0 * (turns entry).direction.value.re
        rewrite [Fraction.one_mul, Fraction.zero_mul, Fraction.Arithmetic.sub_eq_add_neg_direct]
        change 0 < (turns entry).direction.value.im + 0
        rewrite [Fraction.Field.add_comm _ 0, Fraction.Field.zero_add]
        exact admitted entry (List.Mem.head remaining)
      have moved := (Direction.cross_multiply_pos_iff positive base Direction.one (turns entry).direction).mpr initial
      rewrite [Direction.multiply_one, ← segment.product_eq] at moved
      exact moved
    | succ index =>
      exact retained (fun entry member => admitted entry (List.Mem.tail _ member))
        ⟨index, Nat.lt_of_succ_lt_succ bounded⟩

/-- The first retained original edge reads its actual initial ray at source zero. -/
theorem edge_first_value {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (index : Fin entries.length) (first : index.val = 0) :
    Path.value (original.edge index) parameter 0 = base.value := by
  cases original with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | cons segment tail =>
    rcases index with ⟨index, bounded⟩
    change index = 0 at first
    cases index with
    | zero => exact segment_zero segment
    | succ index => exact False.elim (by omega0)

/-- The last retained original edge reads the actual terminal ray at source one. -/
theorem edge_last_value {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (index : Fin entries.length) (last : index.val + 1 = entries.length) :
    Path.value (original.edge index) parameter 1 = original.terminal.value := by
  induction original with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | @cons base item remaining segment tail retained =>
    rcases index with ⟨index, bounded⟩
    change index + 1 = remaining.length + 1 at last
    cases index with
    | zero =>
      cases remaining with
      | nil =>
        cases tail
        exact segment_one segment
      | cons head rest => exact False.elim (by change 1 = rest.length + 1 + 1 at last; omega0)
    | succ index =>
      exact retained ⟨index, Nat.lt_of_succ_lt_succ bounded⟩ (by change index + 1 = remaining.length; omega0)

/-- Adjacent original realized edges meet at their same retained normalized direction.

Both bounded occurrences belong to the original ordered segment spine.
Structural recursion derives their endpoint equality from each stored
segment's true product; no endpoint, source or count equality is assumed.
-/
theorem edge_meets {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries)
    (first last : Fin entries.length) (adjacent : first.val + 1 = last.val) :
    Path.value (original.edge first) parameter 1 = Path.value (original.edge last) parameter 0 := by
  induction original with
  | nil _ => exact False.elim (Nat.not_lt_zero first.val first.isLt)
  | cons segment tail retained =>
    rcases first with ⟨first, firstBound⟩
    rcases last with ⟨last, lastBound⟩
    change first + 1 = last at adjacent
    cases first with
    | zero =>
      cases last with
      | zero => exact False.elim (by omega0)
      | succ last =>
        have zero : last = 0 := by omega0
        subst last
        exact (segment_one segment).trans
          (edge_first_value tail ⟨0, Nat.lt_of_succ_lt_succ lastBound⟩ rfl).symm
    | succ first =>
      cases last with
      | zero => exact False.elim (by omega0)
      | succ last =>
        exact retained ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
          ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ (by change first + 1 = last; omega0)

/-- The original realized coordinate word has one retained endpoint per original entry. -/
theorem points_length {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) : original.points.length =
      entries.length := by
  induction original with
  | nil _ => rfl
  | cons _ _ retained => exact congrArg (fun count : Nat => count + 1) retained

/-- Each stored original edge has its actual original chain occurrence's exact coordinate endpoints.

The bounded position belongs to the original realized word. Its index is
transported only through the proved entry-count identity; the edge remains
the same stored Segment.edge, with no new affine-edge construction.
-/
theorem edge_eq_chain {positive : 0 < parameter} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries) (index : Fin original.points.length) :
    original.edge ⟨index.val, original.points_length ▸ index.isLt⟩ =
      Gaussian.Path.Segment.segment coordinatePolynomial
        (original.chain.sourceIndex index) (original.chain.targetIndex index) := by
  induction original with
  | nil _ => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | cons segment tail retained =>
    rcases index with ⟨index, bound⟩
    cases index with
    | zero => exact segment.edge_eq
    | succ index => exact retained ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end Realization

namespace Segment

/-- Adopt the same retained segment at an equal whole lifted turn. -/
private def castTurn {base : Direction parameter} {source target : Lifted parameter}
    (original : Segment base source) (same : source = target) : Segment base target := by
  cases same
  exact original

/-- Whole-turn transport retains the original projected product cache. -/
private theorem castTurn_product {base : Direction parameter} {source target : Lifted parameter}
    (original : Segment base source) (same : source = target) :
    (original.castTurn same).product = original.product := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

end Segment

namespace Realization

/-- Adopt the same original realized word at an equal initial direction. -/
def castBase {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    Realization positive turns last entries := by
  cases same
  exact original

/-- Initial-direction transport retains the same original point word. -/
theorem castBase_points {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    (original.castBase same).points = original.points := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Initial-direction transport retains the same original terminal direction. -/
theorem castBase_terminal {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    (original.castBase same).terminal = original.terminal := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Read the original realization's retained initial direction cache. -/
private def initial {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries) :
    Direction parameter :=
  Realization.casesOn original (fun retained => retained)
    (fun {retained} {_entry} {_remaining} _segment _tail => retained)

/-- The retained initial cache has the same original direction index. -/
private theorem initial_eq {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item} (original : Realization positive turns base entries) :
    original.initial = base := by
  cases original <;> exact Eq.trans (by rfl) (Eq.refl _)

/-- Transport a retained realization through pointwise equal whole lifted turns.

The original ordered entries and initial direction remain fixed. Every
segment keeps its projected product, polynomial edge and independent
comparison; only their turn indices and the realization spine are transported.
-/
private def castTurnsFrom {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) :
    {base : Direction parameter} → {entries : List Item} →
      (original : Realization positive turns base entries) →
      (∀ entry ∈ entries, turns entry = target entry) → Realization positive target base entries
  | _, _, .nil base, _ => .nil base
  | _, _, @Realization.cons _ _ _ _ base entry remaining segment tail, same =>
      let headSame : turns entry = target entry := same entry (List.Mem.head remaining)
      let changed : Segment base (target entry) := Segment.castTurn segment headSame
      let retained : Realization positive target segment.product remaining :=
        castTurnsFrom target tail (fun item member => same item (List.Mem.tail entry member))
      let joined : segment.product = changed.product := (Segment.castTurn_product segment headSame).symm
      Realization.cons changed (castBase retained joined)

/-- Whole-turn relabeling retains the same complete ordered point word. -/
private theorem castTurnsFrom_points {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurnsFrom target same).points = original.points := by
  induction original with
  | nil base => exact Eq.trans (by rfl) (Eq.refl _)
  | @cons base entry remaining segment tail retained =>
      dsimp only [castTurnsFrom, points]
      rewrite [castBase_points, Segment.castTurn_product,
        retained (fun item member => same item (List.Mem.tail entry member))]
      rfl

/-- Whole-turn relabeling retains the same actual terminal ray cache. -/
private theorem castTurnsFrom_terminal {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurnsFrom target same).terminal = original.terminal := by
  induction original with
  | nil base => exact Eq.trans (by rfl) (Eq.refl _)
  | @cons base entry remaining segment tail retained =>
      dsimp only [castTurnsFrom, terminal]
      exact (castBase_terminal _ _).trans
        (retained (fun item member => same item (List.Mem.tail entry member)))

/-- Whole-turn relabeling preserves the independently computed complete signed traversal. -/
private theorem castTurnsFrom_turn {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurnsFrom target same).chain.turn = original.chain.turn :=
  (original.castTurnsFrom target same).chain_turn.trans
    ((Lifted.sum_congr positive entries turns target same).symm.trans original.chain_turn.symm)

/-- Initial-direction transport retains the same independently compared original chain. -/
private theorem castBase_chain {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    HEq (original.castBase same).chain original.chain := by
  cases same
  exact HEq.trans (by rfl) (HEq.refl _)

/-- Equal endpoint displays preserve a cons cell formed from the same supplied comparison and tail. -/
private theorem compared_cons_heq {positive : 0 < parameter} {start first last : Canonical}
    {before after : List Canonical} (finish : first = last) (vertices : before = after)
    (source : EdgeComparison coordinatePolynomial parameter start first)
    (target : EdgeComparison coordinatePolynomial parameter start last) (head : HEq source target)
    (left : Chain coordinatePolynomial parameter positive first before)
    (right : Chain coordinatePolynomial parameter positive last after) (tail : HEq left right) :
    HEq (show Chain coordinatePolynomial parameter positive start (first :: before) from .cons source left)
      (show Chain coordinatePolynomial parameter positive start (last :: after) from .cons target right) := by
  cases finish
  cases vertices
  cases eq_of_heq head
  cases eq_of_heq tail
  rfl

/-- Whole-turn transport retains the original compared affine segment. -/
private theorem compared_castTurn {base : Direction parameter} {source target : Lifted parameter}
    (original : Segment base source) (same : source = target) :
    HEq (original.castTurn same).compared original.compared := by
  cases same
  exact HEq.trans (by rfl) (HEq.refl _)

/-- Whole-turn relabeling retains every original compared chain occurrence.

Both the ordered point word and each original scanner cache are transported
only through derived endpoint equalities; no edge or scan is reconstructed.
-/
private theorem castTurnsFrom_chain {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    HEq (original.castTurnsFrom target same).chain original.chain := by
  induction original with
  | nil base => exact HEq.trans (by rfl) (HEq.refl _)
  | @cons base entry remaining segment tail retained =>
      let tailSame := fun item member => same item (List.Mem.tail entry member)
      let headSame := same entry (List.Mem.head remaining)
      let changed := segment.castTurn headSame
      let rest := tail.castTurnsFrom target tailSame
      let joined := (segment.castTurn_product headSame).symm
      have restPoints : (rest.castBase joined).points = tail.points :=
        (rest.castBase_points joined).trans (tail.castTurnsFrom_points target tailSame)
      have restChain : HEq (rest.castBase joined).chain tail.chain :=
        (castBase_chain rest joined).trans (retained tailSame)
      dsimp only [castTurnsFrom, chain]
      exact compared_cons_heq (congrArg point (segment.castTurn_product headSame)) restPoints
        changed.compared segment.compared (compared_castTurn segment headSame)
        (rest.castBase joined).chain tail.chain restChain

/-- Initial-direction transport retains the complete independently compared signed turn. -/
theorem castBase_turn {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    (original.castBase same).chain.turn = original.chain.turn := by
  cases same
  exact Eq.trans (by rfl) (Eq.refl _)

/-- Transport pointwise equal whole turns using the original retained initial cache.

The ordered realization is traversed once. Each Segment cache remains the
same supplied object, and its already stored product supplies the next base.
The initial direction comes from the actual constructor rather than a new
normalization or traversal of the word.
-/
def castTurns {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) : Realization positive target base entries :=
  let retained := original.castBase original.initial_eq.symm
  let changed := retained.castTurnsFrom target same
  changed.castBase original.initial_eq

/-- Whole-turn transport retains the same complete original ordered point word. -/
theorem castTurns_points {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurns target same).points = original.points :=
  (castBase_points _ original.initial_eq).trans
    ((castTurnsFrom_points target _ same).trans (original.castBase_points original.initial_eq.symm))

/-- Whole-turn transport retains the same actual final normalized ray. -/
theorem castTurns_terminal {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurns target same).terminal = original.terminal :=
  (castBase_terminal _ original.initial_eq).trans
    ((castTurnsFrom_terminal target _ same).trans (original.castBase_terminal original.initial_eq.symm))

/-- Whole-turn transport preserves the independently scanned complete signed lift. -/
theorem castTurns_turn {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    (original.castTurns target same).chain.turn = original.chain.turn :=
  (castBase_turn _ original.initial_eq).trans
    ((castTurnsFrom_turn target _ same).trans (original.castBase_turn original.initial_eq.symm))

/-- Whole-turn transport retains the actual original comparison chain and every ordered scan. -/
theorem castTurns_chain {positive : 0 < parameter} {turns : Item → Lifted parameter}
    (target : Item → Lifted parameter) {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries)
    (same : ∀ entry ∈ entries, turns entry = target entry) :
    HEq (original.castTurns target same).chain original.chain :=
  (castBase_chain _ original.initial_eq).trans
    ((castTurnsFrom_chain target _ same).trans (castBase_chain original original.initial_eq.symm))

end Realization

namespace Segment

/-- Realize the same positive scanned turn from a new normalized initial ray.

The source comparison supplies its actual complete turn once. A new affine
segment is independently scanned at the requested base, using the genuine
zero-winding and positive-imaginary conditions on that retained source turn.
-/
def rebase {base : Direction parameter} {turn : Lifted parameter}
    (original : Segment base turn) (target : Direction parameter)
    (winding : turn.winding = 0) (oriented : 0 < turn.direction.value.im) :
    Segment target turn :=
  let reading := original.comparison.traversal.turn
  have readingWinding : reading.winding = 0 :=
    (congrArg Lifted.winding original.turn_eq).trans winding
  have readingOriented : 0 < reading.direction.value.im := by
    change 0 < original.comparison.traversal.turn.direction.value.im
    rewrite [original.turn_eq]
    exact oriented
  let realized := ofTurn target reading readingWinding readingOriented
  realized.castTurn original.turn_eq

/-- The rebased segment retains the complete turn of the supplied source scan. -/
theorem rebase_turn {base : Direction parameter} {turn : Lifted parameter}
    (original : Segment base turn) (target : Direction parameter)
    (winding : turn.winding = 0) (oriented : 0 < turn.direction.value.im) :
    (original.rebase target winding oriented).comparison.traversal.turn =
      original.comparison.traversal.turn :=
  (original.rebase target winding oriented).turn_eq.trans original.turn_eq.symm

end Segment

namespace Realization

/-- Independently realize the same retained positive segments from a new initial ray.

The original realization supplies each cached source comparison in order.
Each missing target segment is constructed once from that comparison's full
turn, and its stored product supplies the following target base.
-/
def rebase {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (target : Direction parameter)
    (admitted : ∀ entry ∈ entries, (turns entry).winding = 0 ∧
      0 < (turns entry).direction.value.im) : Realization positive turns target entries :=
  match original with
  | .nil _ => .nil target
  | .cons segment tail =>
      let evidence := admitted _ (List.Mem.head _)
      let changed := segment.rebase target evidence.1 evidence.2
      let retained := tail.rebase changed.product
        (fun entry member => admitted entry (List.Mem.tail _ member))
      .cons changed retained
termination_by structural original

/-- Rebasing preserves the complete independently compared ordered signed turn. -/
theorem rebase_turn {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (target : Direction parameter)
    (admitted : ∀ entry ∈ entries, (turns entry).winding = 0 ∧
      0 < (turns entry).direction.value.im) :
    (original.rebase target admitted).chain.turn = original.chain.turn :=
  (original.rebase target admitted).chain_turn.trans original.chain_turn.symm

/-- The rebased terminal ray uses the same complete ordered turn direction. -/
theorem rebase_terminal {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (target : Direction parameter)
    (admitted : ∀ entry ∈ entries, (turns entry).winding = 0 ∧
      0 < (turns entry).direction.value.im) :
    (original.rebase target admitted).terminal =
      Direction.multiply positive target original.chain.turn.direction :=
  (original.rebase target admitted).terminal_eq.trans
    (congrArg (fun turn : Lifted parameter => Direction.multiply positive target turn.direction)
      original.chain_turn.symm)

end Realization

namespace Segment

/-- The actual normalized coordinate-segment scan sends its original source ray to its original target ray. -/
private theorem coordinate_product (base last : Direction parameter)
    (comparison : EdgeComparison coordinatePolynomial parameter (point base) (point last)) :
    last = Direction.multiply comparison.traversal.positive base comparison.traversal.turn.direction := by
  have initial := (@Chain.edge_initial_direction coordinatePolynomial parameter (point base) (point last)
    comparison (point_nonzero base)).trans (vertexDirection_point base (point_nonzero base))
  have terminal := (@Chain.edge_terminal_direction coordinatePolynomial parameter (point base) (point last)
    comparison (point_nonzero last)).trans (vertexDirection_point last (point_nonzero last))
  have product := congrArg Lifted.direction comparison.traversal.initial_compose_turn
  change Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction
      comparison.traversal.turn.direction =
    Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction Direction.one at product
  rewrite [Direction.multiply_one, initial, terminal] at product
  exact product.symm

/-- Exact edge identity transports the erased endpoint-product proof for the same supplied comparison. -/
private theorem comparison_product (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) :
    last = Direction.multiply comparison.traversal.positive base comparison.traversal.turn.direction :=
  Eq.ndrec (motive := fun actualEdge => ∀ actual : Path.Winding.Comparison actualEdge parameter,
    last = Direction.multiply actual.traversal.positive base actual.traversal.turn.direction)
    (coordinate_product base last) edgeOriginal.symm comparison

/-- Adopt the same normalized affine comparison as a segment with its actual independently computed full turn.

The original edge, cover, endpoint normalization caches and comparison are
retained. Its true segment equation identifies the endpoint rays, and the
original traversal composition derives the projected product. No supplied
turn or winding equation is a construction premise.
-/
def ofComparison (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) : Segment base comparison.traversal.turn :=
  { product := last
    product_eq := comparison_product base last edge edgeOriginal comparison
    edge := edge
    edge_eq := edgeOriginal
    comparison := comparison
    turn_eq := rfl }

/-- The supplied-comparison constructor retains its original product ray, edge and independent scan objects. -/
private theorem ofComparison_original_proof (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) :
    (ofComparison base last edge edgeOriginal comparison).product = last ∧
      (ofComparison base last edge edgeOriginal comparison).edge = edge ∧
      HEq (ofComparison base last edge edgeOriginal comparison).comparison comparison := ⟨rfl, rfl, HEq.rfl⟩

/-- Read the same retained normalized endpoint ray from the supplied-comparison segment. -/
theorem ofComparison_product (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) :
    (ofComparison base last edge edgeOriginal comparison).product = last :=
  (ofComparison_original_proof base last edge edgeOriginal comparison).1

/-- Read the same supplied original edge from the adopted segment. -/
theorem ofComparison_edge (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) :
    (ofComparison base last edge edgeOriginal comparison).edge = edge :=
  (ofComparison_original_proof base last edge edgeOriginal comparison).2.1

/-- The segment retains the complete supplied comparison through its exact original dependent edge index. -/
theorem ofComparison_comparison (base last : Direction parameter) (edge : PolynomialEdge)
    (edgeOriginal : edge = Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point last))
    (comparison : Path.Winding.Comparison edge parameter) :
    HEq (ofComparison base last edge edgeOriginal comparison).comparison comparison :=
  (ofComparison_original_proof base last edge edgeOriginal comparison).2.2

/-- The same raw endpoint samples retain a strict selected-coordinate product after their positive normalization. -/
private theorem normalized_product {edge : PolynomialEdge} (comparison : Path.Winding.Comparison edge parameter)
    (imaginary : Bool) (products : comparison.CoordinateProducts imaginary) :
    0 < (if imaginary then comparison.traversal.initial.direction.value.im
        else comparison.traversal.initial.direction.value.re) *
      (if imaginary then comparison.traversal.terminal.direction.value.im
        else comparison.traversal.terminal.direction.value.re) := by
  have first : (if imaginary then edge.imagPart else edge.realPart).eval comparison.interval.lower =
      comparison.traversal.initial.length *
        (if imaginary then comparison.traversal.initial.direction.value.im
          else comparison.traversal.initial.direction.value.re) := by
    cases imaginary
    · exact congrArg Pair.re comparison.traversal.initial.source_eq
    · exact congrArg Pair.im comparison.traversal.initial.source_eq
  have last : (if imaginary then edge.imagPart else edge.realPart).eval comparison.interval.upper =
      comparison.traversal.terminal.length *
        (if imaginary then comparison.traversal.terminal.direction.value.im
          else comparison.traversal.terminal.direction.value.re) := by
    cases imaginary
    · exact congrArg Pair.re comparison.traversal.terminal.source_eq
    · exact congrArg Pair.im comparison.traversal.terminal.source_eq
  have actual := products comparison.interval.upper ⟨comparison.interval.valid, Fraction.Order.Basic.le_refl _⟩
  rewrite [first, last] at actual
  exact Fraction.Order.Arithmetic.pos_of_mul_pos_right_direct
    (actual.trans_eq (Fraction.Field.mul_pair_swap _ _ _ _))
    (Fraction.Order.Arithmetic.mul_pos_direct comparison.traversal.initial.positive
      comparison.traversal.terminal.positive).le

/-- A strict product gives a positive minimum of the same two retained selected-coordinate squares. -/
private theorem pivot_minimum (first last : Direction parameter) (imaginary : Bool)
    (product : 0 < (if imaginary then first.value.im else first.value.re) *
      (if imaginary then last.value.im else last.value.re)) :
    0 < min ((if imaginary then first.value.im else first.value.re) ^ 2)
      ((if imaginary then last.value.im else last.value.re) ^ 2) := by
  have firstNonzero : (if imaginary then first.value.im else first.value.re) ≠ 0 := by
    intro zero
    rewrite [zero, Fraction.Field.zero_mul_direct] at product
    exact product.2 product.1
  have lastNonzero : (if imaginary then last.value.im else last.value.re) ≠ 0 := by
    intro zero
    rewrite [zero, Fraction.Field.mul_zero_direct] at product
    exact product.2 product.1
  exact Fraction.Order.Basic.lt_min (Fraction.Order.Arithmetic.exact_rational_sq_pos firstNonzero)
    (Fraction.Order.Arithmetic.exact_rational_sq_pos lastNonzero)

/-- Actual affine endpoint readbacks identify both original sample lengths as the true positive endpoint weights. -/
private theorem affine_endpoint_weights {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1) :
    (⟨start.re, start.im⟩ : Pair Rational parameter) =
        Pair.scale comparison.traversal.initial.length comparison.traversal.initial.direction.value ∧
      (⟨finish.re, finish.im⟩ : Pair Rational parameter) =
        Pair.scale comparison.traversal.terminal.length comparison.traversal.terminal.direction.value := by
  have firstValue : Path.value edge parameter comparison.interval.lower =
      (⟨start.re, start.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change edge.realPart.eval comparison.interval.lower = start.re
      rewrite [comparison.start_eq, first, real 0]
      rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.add_comm _ 0, Fraction.Field.zero_add]
      rfl
    · change edge.imagPart.eval comparison.interval.lower = start.im
      rewrite [comparison.start_eq, first, imaginary 0]
      rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.add_comm _ 0, Fraction.Field.zero_add]
      rfl
  have lastValue : Path.value edge parameter comparison.interval.upper =
      (⟨finish.re, finish.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · change edge.realPart.eval comparison.interval.upper = finish.re
      rewrite [comparison.stop_eq, last, real 1, Fraction.Field.one_mul,
        Fraction.Arithmetic.sub_eq_add_neg_direct, Fraction.Field.add_comm finish.re (-start.re),
        ← Fraction.Field.add_assoc, Fraction.Field.add_comm start.re (-start.re),
        Fraction.Field.neg_add_cancel, Fraction.Field.zero_add]
      rfl
    · change edge.imagPart.eval comparison.interval.upper = finish.im
      rewrite [comparison.stop_eq, last, imaginary 1, Fraction.Field.one_mul,
        Fraction.Arithmetic.sub_eq_add_neg_direct, Fraction.Field.add_comm finish.im (-start.im),
        ← Fraction.Field.add_assoc, Fraction.Field.add_comm start.im (-start.im),
        Fraction.Field.neg_add_cancel, Fraction.Field.zero_add]
      rfl
  exact ⟨firstValue.symm.trans comparison.traversal.initial.source_eq,
    lastValue.symm.trans comparison.traversal.terminal.source_eq⟩

/-- Both actual affine scans have the same full turn and raw reading under their original endpoint sample lengths. -/
private theorem normalized_readings {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis)
    (normalized : EdgeComparison coordinatePolynomial parameter
      (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction)) :
    comparison.traversal.turn = normalized.traversal.turn ∧
      edge.doubledWinding = (Gaussian.Path.Segment.segment coordinatePolynomial
        (point comparison.traversal.initial.direction)
        (point comparison.traversal.terminal.direction)).doubledWinding := by
  have endpointWeights := affine_endpoint_weights comparison start finish real imaginary first last
  have normalizedProducts := Path.Winding.Comparison.coordinate_products_of_segment
    (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction) normalized
    axis (normalized_product comparison axis products)
  exact Path.Winding.Comparison.readings_eq_of_affine_endpoint_scale_of_products normalized comparison
    (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction) start finish
    (fun time => Gaussian.Path.Segment.coordinate_real _ _ time)
    (fun time => Gaussian.Path.Segment.coordinate_imaginary _ _ time) real imaginary
    rfl rfl first last comparison.traversal.initial.length comparison.traversal.terminal.length
    comparison.traversal.initial.positive comparison.traversal.terminal.positive
    endpointWeights.1 endpointWeights.2 axis axis normalizedProducts products

/-- Construct the missing normalized segment from the same independently retained strict affine scan.

The original endpoint directions and lengths supply the exact positive
endpoint weights. A genuine selected-coordinate product constructs one
new normalized pivot minimum, affine edge and independent clearance scan.
The two actual whole-path scans derive the full signed turn correspondence,
including collinear and stationary cases. The original raw comparison is
never replaced or rescanned, and no desired winding or count is supplied.
-/
def ofAffineComparison {edge : PolynomialEdge} (comparison : Path.Winding.Comparison edge parameter)
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis) :
    Segment comparison.traversal.initial.direction comparison.traversal.turn :=
  let base := comparison.traversal.initial.direction
  let terminal := comparison.traversal.terminal.direction
  let firstPivot := if axis then base.value.im else base.value.re
  let lastPivot := if axis then terminal.value.im else terminal.value.re
  let floor := min (firstPivot * firstPivot) (lastPivot * lastPivot)
  have floorOriginal : floor = min ((if axis then base.value.im else base.value.re) ^ 2)
      ((if axis then terminal.value.im else terminal.value.re) ^ 2) := by
    rewrite [pow_two, pow_two]
    rfl
  let normalizedEdge := Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point terminal)
  have normalizedProduct := normalized_product comparison axis products
  have floorPositive := floorOriginal.symm ▸ pivot_minimum base terminal axis normalizedProduct
  let retained := Path.Winding.Comparison.ofSegmentPivot comparison.traversal.positive normalizedEdge
    (point base) (point terminal) rfl axis floor floorPositive
    (floorOriginal.trans_le (Fraction.Order.Basic.min_le_left _ _))
    (floorOriginal.trans_le (Fraction.Order.Basic.min_le_right _ _)) normalizedProduct.le
  let actual := ofComparison base terminal normalizedEdge rfl retained
  have reading := normalized_readings comparison start finish real imaginary first last axis products retained
  actual.castTurn reading.1.symm

/-- Exact turn-index transport retains the same already materialized normalized edge. -/
private theorem castTurn_edge_retained {base : Direction parameter} {source target : Lifted parameter}
    (original : Segment base source) (same : source = target) : (original.castTurn same).edge = original.edge := by
  cases same
  rfl

/-- The normalized chord ends at the same original raw scanner's retained terminal direction. -/
theorem ofAffineComparison_product {edge : PolynomialEdge} (comparison : Path.Winding.Comparison edge parameter)
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis) :
    (ofAffineComparison comparison start finish real imaginary first last
      axis products).product = comparison.traversal.terminal.direction := by
  dsimp only [ofAffineComparison]
  exact (castTurn_product _ _).trans (ofComparison_product _ _ _ _ _)

/-- The normalized chord retains its one new coordinate edge between the same original raw endpoint directions. -/
theorem ofAffineComparison_edge {edge : PolynomialEdge} (comparison : Path.Winding.Comparison edge parameter)
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis) :
    (ofAffineComparison comparison start finish real imaginary first last
      axis products).edge =
      Gaussian.Path.Segment.segment coordinatePolynomial (point comparison.traversal.initial.direction)
        (point comparison.traversal.terminal.direction) := by
  dsimp only [ofAffineComparison]
  exact (castTurn_edge_retained _ _).trans (ofComparison_edge _ _ _ _ _)

/-- Both independently scanned raw and normalized affine paths have the same full original raw-four reading. -/
theorem ofAffineComparison_raw {edge : PolynomialEdge} (comparison : Path.Winding.Comparison edge parameter)
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis) :
    (ofAffineComparison comparison start finish real imaginary first last
      axis products).edge.doubledWinding = edge.doubledWinding := by
  have edgeOriginal := ofAffineComparison_edge comparison start finish real imaginary first last axis products
  let retained := (ofAffineComparison comparison start finish real imaginary first last
      axis products).comparison.cast edgeOriginal
  have reading := normalized_readings comparison start finish real imaginary first last axis products retained
  exact (congrArg (fun original : PolynomialEdge => original.doubledWinding) edgeOriginal).trans reading.2.symm

/-- A genuine nonzero sample scale recovers the same normalized coordinate by its retained inverse. -/
private theorem inverse_sample_coordinate (length source normalized : Rational) (nonzero : length ≠ 0)
    (original : source = length * normalized) : normalized = length⁻¹ * source := by
  calc
    normalized = 1 * normalized := (Fraction.Field.one_mul normalized).symm
    _ = (length⁻¹ * length) * normalized :=
      congrArg (fun factor : Rational => factor * normalized) (Fraction.Field.inv_mul_cancel length nonzero).symm
    _ = length⁻¹ * (length * normalized) := Fraction.Field.mul_assoc _ _ _
    _ = length⁻¹ * source := congrArg (fun coordinate : Rational => length⁻¹ * coordinate) original.symm

/-- The actual normalized chord endpoints are the original affine endpoints scaled by the same saved sample lengths.

The complete raw endpoint samples supply their genuine positive lengths
and original value equations. Their inverse scalings identify both actual
normalized endpoint coordinates, without deriving a path or source reading
from projected direction, endpoint phase or full-turn equality.
-/
theorem ofAffineComparison_weighted_endpoints {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (axis : Bool) (products : comparison.CoordinateProducts axis) :
    point comparison.traversal.initial.direction =
        (⟨comparison.traversal.initial.length⁻¹ * start.re,
          comparison.traversal.initial.length⁻¹ * start.im⟩ : Canonical) ∧
      point (ofAffineComparison comparison start finish real imaginary first last axis products).product =
        (⟨comparison.traversal.terminal.length⁻¹ * finish.re,
          comparison.traversal.terminal.length⁻¹ * finish.im⟩ : Canonical) := by
  have retained := affine_endpoint_weights comparison start finish real imaginary first last
  constructor
  · apply Canonical.ext
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.initial.positive.ne'
        (congrArg Pair.re retained.1)
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.initial.positive.ne'
        (congrArg Pair.im retained.1)
  · rewrite [ofAffineComparison_product]
    apply Canonical.ext
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.terminal.positive.ne'
        (congrArg Pair.re retained.2)
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.terminal.positive.ne'
        (congrArg Pair.im retained.2)

end Segment

namespace Realization

open Purelib.Topology.Chain

/-- Equal-base adoption retains the entire original realization object through its erased direction transport. -/
theorem castBase_original {positive : 0 < parameter} {turns : Item → Lifted parameter}
    {first last : Direction parameter} {entries : List Item}
    (original : Realization positive turns first entries) (same : first = last) :
    HEq (original.castBase same) original := by
  cases same
  exact HEq.rfl

/-- Assemble arbitrary supplied original segments in their same ordered word and genuine endpoint path.

Each occurrence reads its supplied segment once. The actual endpoint path
identifies the first ray and supplies the same tail meeting. Exact base
transport retains every segment, edge and independently computed scanner;
no positive-turn restriction or desired lift/count relation is assumed.
-/
def ofSegments (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry)) :
    (word : List Item) → {first last : Direction parameter} →
      PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) word first last →
        Realization positive turns first word
  | [], first, _, _ => .nil first
  | entry :: remaining, _, _, path =>
      (Realization.cons (segments entry)
        (ofSegments positive turns initial segments remaining path.cons_tail)).castBase path.cons_start.symm

/-- Empty segment adoption constructs only the genuine original empty realization at its supplied initial ray. -/
private theorem ofSegments_nil_proof (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) [] first last) :
    ofSegments positive turns initial segments [] path = Realization.nil first := rfl

/-- Read the exact original empty constructor branch without exposing its implementation. -/
theorem ofSegments_nil (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun entry => (segments entry).product) [] first last) :
    ofSegments positive turns initial segments [] path = Realization.nil first :=
  ofSegments_nil_proof positive turns initial segments path

/-- Nonempty adoption retains the exact supplied head segment and original recursive tail before base transport. -/
private theorem ofSegments_cons_proof (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (entry : Item) (remaining : List Item) {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun item => (segments item).product) (entry :: remaining) first last) :
    ofSegments positive turns initial segments (entry :: remaining) path =
      (Realization.cons (segments entry)
        (ofSegments positive turns initial segments remaining path.cons_tail)).castBase path.cons_start.symm := rfl

/-- Read the exact original nonempty constructor branch without exposing its implementation. -/
theorem ofSegments_cons (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (entry : Item) (remaining : List Item) {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun item => (segments item).product) (entry :: remaining) first last) :
    ofSegments positive turns initial segments (entry :: remaining) path =
      (Realization.cons (segments entry)
        (ofSegments positive turns initial segments remaining path.cons_tail)).castBase path.cons_start.symm :=
  ofSegments_cons_proof positive turns initial segments entry remaining path

/-- The same genuine finite endpoint path identifies the assembled realization's actual terminal ray. -/
theorem ofSegments_terminal (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (word : List Item) {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun item => (segments item).product) word first last) :
    (ofSegments positive turns initial segments word path).terminal = last := by
  induction word generalizing first last with
  | nil =>
      rewrite [ofSegments_nil]
      exact path.nil_eq
  | cons entry remaining retained =>
      rewrite [ofSegments_cons, castBase_terminal]
      exact retained path.cons_tail

end Realization

namespace Segment

/-- Actual affine endpoint samples retain a nonzero determinant after their positive normalization. -/
private theorem normalized_noncollinear {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    (point comparison.traversal.initial.direction).re * (point comparison.traversal.terminal.direction).im -
      (point comparison.traversal.initial.direction).im * (point comparison.traversal.terminal.direction).re ≠ 0 := by
  have weights := affine_endpoint_weights comparison start finish real imaginary first last
  have initialReal := congrArg Pair.re weights.1
  have initialImaginary := congrArg Pair.im weights.1
  have terminalReal := congrArg Pair.re weights.2
  have terminalImaginary := congrArg Pair.im weights.2
  dsimp only [Pair.scale] at initialReal initialImaginary terminalReal terminalImaginary
  intro zero
  have determinant : start.re * finish.im - start.im * finish.re =
      comparison.traversal.initial.length * comparison.traversal.terminal.length *
        ((point comparison.traversal.initial.direction).re * (point comparison.traversal.terminal.direction).im -
          (point comparison.traversal.initial.direction).im * (point comparison.traversal.terminal.direction).re) := by
    rewrite [initialReal, initialImaginary, terminalReal, terminalImaginary]
    dsimp only [point, Pair.scale]
    ring1
  rewrite [zero, Fraction.Field.mul_zero_direct] at determinant
  exact noncollinear determinant

/-- Noncollinear endpoint normalization retains both complete original signed scan readings. -/
private theorem noncollinear_readings {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0)
    (normalized : EdgeComparison coordinatePolynomial parameter
      (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction)) :
    comparison.traversal.turn = normalized.traversal.turn ∧
      edge.doubledWinding = (Gaussian.Path.Segment.segment coordinatePolynomial
        (point comparison.traversal.initial.direction)
        (point comparison.traversal.terminal.direction)).doubledWinding := by
  have weights := affine_endpoint_weights comparison start finish real imaginary first last
  exact Path.Winding.Comparison.readings_eq_of_affine_endpoint_scale normalized comparison
    (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction) start finish
    (fun time => Gaussian.Path.Segment.coordinate_real _ _ time)
    (fun time => Gaussian.Path.Segment.coordinate_imaginary _ _ time) real imaginary
    rfl rfl first last comparison.traversal.initial.length comparison.traversal.terminal.length
    comparison.traversal.initial.positive comparison.traversal.terminal.positive weights.1 weights.2
    (normalized_noncollinear comparison start finish real imaginary first last noncollinear)

/-- Construct the normalized original segment from a genuinely retained noncollinear affine scan.

The actual endpoint sample lengths and directions remain the geometric
parents. Their determinant supplies clearance. The complete signed scan
law derives the normalized turn, including cut and axis corrections;
no winding or reference reading is supplied as a premise.
-/
def ofNoncollinearComparison {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    Segment comparison.traversal.initial.direction comparison.traversal.turn :=
  let base := comparison.traversal.initial.direction
  let terminal := comparison.traversal.terminal.direction
  let normalizedEdge := Gaussian.Path.Segment.segment coordinatePolynomial (point base) (point terminal)
  let retained := Path.Winding.Comparison.ofSegmentEdge comparison.traversal.positive normalizedEdge
    (point base) (point terminal) rfl
    (normalized_noncollinear comparison start finish real imaginary first last noncollinear)
  let actual := ofComparison base terminal normalizedEdge rfl retained
  actual.castTurn (noncollinear_readings comparison start finish real imaginary first last noncollinear retained).1.symm

/-- The noncollinear constructor retains the same original terminal sample ray. -/
theorem ofNoncollinearComparison_product {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    (ofNoncollinearComparison comparison start finish real imaginary first last noncollinear).product =
      comparison.traversal.terminal.direction := by
  dsimp only [ofNoncollinearComparison]
  rewrite [castTurn_product, ofComparison_product]
  rfl

/-- The noncollinear constructor retains its actual normalized edge and original endpoint sample owners. -/
theorem ofNoncollinearComparison_edge {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    (ofNoncollinearComparison comparison start finish real imaginary first last noncollinear).edge =
      Gaussian.Path.Segment.segment coordinatePolynomial (point comparison.traversal.initial.direction)
        (point comparison.traversal.terminal.direction) := by
  dsimp only [ofNoncollinearComparison]
  rewrite [castTurn_edge_retained, ofComparison_edge]
  rfl

/-- Noncollinear normalization preserves the entire original raw-four reading, including open endpoint phases. -/
theorem ofNoncollinearComparison_raw {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    (ofNoncollinearComparison comparison start finish real imaginary first last noncollinear).edge.doubledWinding =
      edge.doubledWinding := by
  rewrite [ofNoncollinearComparison_edge]
  let normalizedEdge := Gaussian.Path.Segment.segment coordinatePolynomial
    (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction)
  let retained := Path.Winding.Comparison.ofSegmentEdge comparison.traversal.positive normalizedEdge
    (point comparison.traversal.initial.direction) (point comparison.traversal.terminal.direction) rfl
    (normalized_noncollinear comparison start finish real imaginary first last noncollinear)
  exact (noncollinear_readings comparison start finish real imaginary first last noncollinear retained).2.symm

/-- The actual normalized chord endpoints are the original affine endpoints scaled by the same saved sample lengths.

The complete raw endpoint samples supply their genuine positive lengths
and original value equations. Their inverse scalings identify both actual
normalized endpoint coordinates, without deriving a path or source reading
from projected direction, endpoint phase or full-turn equality.
-/
theorem ofNoncollinearComparison_weighted_endpoints {edge : PolynomialEdge}
    (comparison : Path.Winding.Comparison edge parameter) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (first : edge.start = 0) (last : edge.stop = 1)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    point comparison.traversal.initial.direction =
        (⟨comparison.traversal.initial.length⁻¹ * start.re,
          comparison.traversal.initial.length⁻¹ * start.im⟩ : Canonical) ∧
      point (ofNoncollinearComparison comparison start finish real imaginary first last noncollinear).product =
        (⟨comparison.traversal.terminal.length⁻¹ * finish.re,
          comparison.traversal.terminal.length⁻¹ * finish.im⟩ : Canonical) := by
  have retained := affine_endpoint_weights comparison start finish real imaginary first last
  constructor
  · apply Canonical.ext
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.initial.positive.ne'
        (congrArg Pair.re retained.1)
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.initial.positive.ne'
        (congrArg Pair.im retained.1)
  · rewrite [ofNoncollinearComparison_product]
    apply Canonical.ext
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.terminal.positive.ne'
        (congrArg Pair.re retained.2)
    · exact inverse_sample_coordinate _ _ _ comparison.traversal.terminal.positive.ne'
        (congrArg Pair.im retained.2)

end Segment

namespace Realization

open Purelib.Topology.Chain

/-- Supplied segment adoption retains exactly the original ordered normalized endpoint word.

Each original segment contributes its same retained product once. The
actual endpoint certificate transports only the base of the recursive
spine; no edge, normalization or independent scanner is reconstructed.
-/
theorem ofSegments_points (positive : 0 < parameter) (turns : Item → Lifted parameter)
    (initial : Item → Direction parameter) (segments : ∀ entry, Segment (initial entry) (turns entry))
    (word : List Item) {first last : Direction parameter}
    (path : PathBoundary.PathEndpoints initial (fun item => (segments item).product) word first last) :
    (ofSegments positive turns initial segments word path).points =
      word.map (fun item => point (segments item).product) := by
  induction word generalizing first last with
  | nil =>
    rewrite [ofSegments_nil]
    rfl
  | cons entry remaining retained =>
    rewrite [ofSegments_cons, castBase_points]
    exact congrArg (List.cons (point (segments entry).product)) (retained path.cons_tail)

end Realization

end Purelib.Geometry.Rational.Polygon.Turning
