module
import Purelib.Geometry.Plane.Sector.Splitting
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Geometry.Triangles.Metric.Insertion
public import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Splitting an original rational metric triangle edge

The retained interpolation point produces two new triangles in the original
metric. The endpoint corners retain their positive rays, the opposite corner
splits with its lift, and the inserted edge star has exactly a half turn.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic
open Purelib.Data.List
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Point.Vector (displacement)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {form : Gram Rational} {a b c p q r : Point Rational}

namespace Corner

/-- A retained positive rescaling of the actual corner pair preserves its full canonical lifted turn. -/
theorem lifted_eq_of_turn_scale (positive : form.Positive) (original : Corner form a b c)
    (target : Corner form p q r) (factor : Rational) (factorPositive : 0 < factor)
    (same : target.turn = Pair.scale factor original.turn) :
    target.lifted positive = original.lifted positive := by
  have direction : target.direction = original.direction := by
    apply Direction.ext
    change Direction.normalizedPair target.turn = Direction.normalizedPair original.turn
    rewrite [same]
    exact congrArg Direction.value (Direction.ofPair_scale factor factorPositive original.turn original.turn_ne_zero)
  exact congrArg (Lifted.positiveTurn positive.2) direction

end Corner

set_option genInjectivity false in
/-- The two retained child triangle dissections of an original metric edge split.

Their indices preserve both old endpoints, the opposite original vertex,
the exact interpolation point and the same original Gram form.
-/
structure EdgeSplit (original : Dissection form a b c) (edge : Point.SegmentPoint a b) where
  /-- The child triangle containing the first original endpoint. -/
  first : Dissection form a edge.point c
  /-- The child triangle containing the second original endpoint. -/
  second : Dissection form edge.point b c

constructive_injectivity EdgeSplit

namespace EdgeSplit

variable {original : Dissection form a b c} {edge : Point.SegmentPoint a b}

/-- Compute both new triangle banks once from the same retained interpolation point. -/
@[expose] def ofSegment (positive : form.Positive) (original : Dissection form a b c)
    (edge : Point.SegmentPoint a b) : EdgeSplit original edge :=
  let orientation : 0 < positionDeterminant (displacement a b) (displacement a c) := by
    have orientation := original.first.oriented
    rewrite [original.first.turn_readback] at orientation
    exact orientation
  let orientations := edge.oriented c orientation
  ⟨Dissection.ofVertices form positive a edge.point c orientations.1,
    Dissection.ofVertices form positive edge.point b c orientations.2⟩

/-- The first old endpoint's corner pair has precisely the retained interpolation scale. -/
theorem first_turn (value : EdgeSplit original edge) :
    value.first.first.turn = Pair.scale edge.fraction original.first.turn := by
  rewrite [value.first.first.turn_readback, original.first.turn_readback]
  unfold corner
  rewrite [edge.first_displacement]
  apply Pair.ext <;> unfold Gram.turn Gram.pairing Pair.scale positionDeterminant <;> ring1

/-- The second old endpoint's corner pair has precisely the retained complementary scale. -/
theorem second_turn (value : EdgeSplit original edge) :
    value.second.second.turn = Pair.scale (1 - edge.fraction) original.second.turn := by
  rewrite [value.second.second.turn_readback, original.second.turn_readback]
  unfold corner
  rewrite [edge.second_displacement]
  apply Pair.ext <;> unfold Gram.turn Gram.pairing Pair.scale positionDeterminant <;> ring1

/-- The first old endpoint retains its complete original lifted corner. -/
theorem first_corner (positive : form.Positive) (value : EdgeSplit original edge) :
    value.first.first.lifted positive = original.first.lifted positive :=
  Corner.lifted_eq_of_turn_scale positive original.first value.first.first edge.fraction edge.positive value.first_turn

/-- The second old endpoint retains its complete original lifted corner. -/
theorem second_corner (positive : form.Positive) (value : EdgeSplit original edge) :
    value.second.second.lifted positive = original.second.lifted positive :=
  Corner.lifted_eq_of_turn_scale positive original.second value.second.second (1 - edge.fraction)
    edge.complement_positive value.second_turn

/-- The opposite old vertex retains its original lifted corner through the two actual child sectors. -/
theorem third_corner (positive : form.Positive) (value : EdgeSplit original edge) :
    Lifted.compose (value.first.third.lifted positive) (value.second.third.lifted positive) =
      original.third.lifted positive :=
  Corner.lifted_split positive original.third value.first.third value.second.third

/-- The two actual retained corner sectors at the inserted edge point. -/
@[expose] def edgeSum (positive : form.Positive) (value : EdgeSplit original edge) : Lifted form.determinant :=
  Lifted.compose (value.first.second.lifted positive) (value.second.first.lifted positive)

/-- The inserted point's two retained corner sectors give an actual lifted half turn.

The original positive interpolation fraction and complement identify
opposite bounding rays. The actual cached inward ray and strict orientation
resolve the branch carry in the same original Gram parameter.
-/
theorem edgeSum_eq_halfTurn (positive : form.Positive) (value : EdgeSplit original edge) :
    value.edgeSum positive = Lifted.halfTurn positive.2 := by
  let first := displacement a b
  let middle := displacement edge.point c
  have firstNonzero : first ≠ ⟨0, 0⟩ := by
    intro zero
    exact original.first.vectors_nonzero.1 (original.first.left_eq.trans zero)
  have middleNonzero : middle ≠ ⟨0, 0⟩ := by
    intro zero
    exact value.second.first.vectors_nonzero.2 (value.second.first.right_eq.trans zero)
  have oppositeNonzero : Point.Vector.opposite first ≠ ⟨0, 0⟩ := by
    intro zero
    have twice := congrArg Point.Vector.opposite zero
    rewrite [Point.Vector.opposite_opposite] at twice
    exact firstNonzero twice
  have initialTurn : value.second.first.turn =
      Pair.scale (1 - edge.fraction) (form.turn first middle) := by
    rewrite [value.second.first.turn_readback]
    change form.turn (displacement edge.point b) middle = _
    rewrite [Point.Vector.displacement_reverse b edge.point, edge.second_displacement]
    apply Pair.ext <;>
      dsimp only [first, middle, Gram.turn, Gram.pairing, Pair.scale, positionDeterminant,
        displacement, Point.Vector.opposite] <;> ring1
  have terminalTurn : value.first.second.turn =
      Pair.scale edge.fraction (form.turn middle (Point.Vector.opposite first)) := by
    rewrite [value.first.second.turn_readback]
    change form.turn middle (displacement edge.point a) = _
    rewrite [Point.Vector.displacement_reverse a edge.point, edge.first_displacement]
    apply Pair.ext <;>
      dsimp only [first, middle, Gram.turn, Gram.pairing, Pair.scale, positionDeterminant,
        Point.Vector.opposite] <;> ring1
  have orientation : 0 < positionDeterminant first middle := by
    have cached := value.second.first.oriented
    rewrite [initialTurn] at cached
    change 0 < (1 - edge.fraction) * positionDeterminant first middle at cached
    exact Arithmetic.pos_of_mul_pos_right_direct cached
      edge.complement_positive.le
  have initialDirection : value.second.first.direction =
      form.direction positive first middle firstNonzero middleNonzero := by
    apply Direction.ext
    change Direction.normalizedPair value.second.first.turn = Direction.normalizedPair (form.turn first middle)
    rewrite [initialTurn]
    exact congrArg Direction.value (Direction.ofPair_scale (1 - edge.fraction) edge.complement_positive
      (form.turn first middle) (form.turn_ne_zero positive first middle firstNonzero middleNonzero))
  have terminalDirection : value.first.second.direction = form.direction positive middle
      (Point.Vector.opposite first) middleNonzero oppositeNonzero := by
    apply Direction.ext
    change Direction.normalizedPair value.first.second.turn =
      Direction.normalizedPair (form.turn middle (Point.Vector.opposite first))
    rewrite [terminalTurn]
    exact congrArg Direction.value (Direction.ofPair_scale edge.fraction edge.positive
      (form.turn middle (Point.Vector.opposite first))
      (form.turn_ne_zero positive middle (Point.Vector.opposite first) middleNonzero oppositeNonzero))
  change Lifted.compose (Lifted.positiveTurn positive.2 value.first.second.direction)
    (Lifted.positiveTurn positive.2 value.second.first.direction) = _
  rewrite [initialDirection, terminalDirection]
  exact (Lifted.compose_comm _ _).trans
    (form.positiveTurn_half positive first middle firstNonzero middleNonzero oppositeNonzero orientation)

/-- Splitting a boundary edge creates zero lifted boundary turning at its inserted point. -/
theorem boundaryTurning_eq_zero (positive : form.Positive) (value : EdgeSplit original edge) :
    Lifted.compose (Lifted.halfTurn positive.2) (value.edgeSum positive).inverse = Lifted.zero positive.2 := by
  rewrite [value.edgeSum_eq_halfTurn positive]
  exact Lifted.compose_inverse _

end EdgeSplit

end Purelib.Geometry.Triangles.Metric

public section

namespace Purelib.Geometry.Triangles.Metric.EdgeSplit

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {form : Gram Rational} {a b c : Point Rational} {original : Dissection form a b c}
  {edge : Point.SegmentPoint a b}

/-- The two retained sectors at an original edge interpolation point partition its actual native half-plane.

Both cached corners and their original Gram form remain operands. The
positive interpolation factors identify their bounding rays; the shared
ray is assigned once, without a coverage or angle-sum premise.
-/
theorem edge_partition (positive : form.Positive) (value : EdgeSplit original edge) (vector : Point Rational) :
    Plane.Sector.HalfTurnContains form (displacement a b) vector ↔
      Plane.Sector.Contains value.first.second.left value.first.second.right vector ∨
        Plane.Sector.Contains value.second.first.left value.second.first.right vector := by
  let first := displacement a b
  let middle := displacement edge.point c
  have initial (tested : Point Rational) : positionDeterminant value.second.first.left tested =
      (1 - edge.fraction) * positionDeterminant first tested := by
    rewrite [value.second.first.left_eq, Point.Vector.displacement_reverse b edge.point,
      edge.second_displacement]
    dsimp only [first, positionDeterminant, displacement, Point.Vector.opposite]
    ring1
  have terminal : positionDeterminant vector value.first.second.right =
      edge.fraction * positionDeterminant vector ⟨-first.x, -first.y⟩ := by
    rewrite [value.first.second.right_eq, Point.Vector.displacement_reverse a edge.point,
      edge.first_displacement]
    dsimp only [first, positionDeterminant, Point.Vector.opposite]
    ring1
  have orientation : 0 < positionDeterminant first middle := by
    have actual := value.second.first.oriented
    rewrite [value.second.first.turn_eq] at actual
    change 0 < positionDeterminant value.second.first.left value.second.first.right at actual
    have read : positionDeterminant value.second.first.left value.second.first.right =
        (1 - edge.fraction) * positionDeterminant first middle := by
      rewrite [value.second.first.right_eq]
      exact initial middle
    rewrite [read] at actual
    exact Arithmetic.pos_of_mul_pos_right_direct actual edge.complement_positive.le
  have original := Plane.Sector.split_halfTurn form positive first middle vector orientation
  have cachedFirst : Plane.Sector.Contains value.second.first.left value.second.first.right vector ↔
      Plane.Sector.Contains first middle vector := by
    change (0 ≤ positionDeterminant value.second.first.left vector ∧
      0 < positionDeterminant vector value.second.first.right) ↔
        (0 ≤ positionDeterminant first vector ∧ 0 < positionDeterminant vector middle)
    rewrite [initial vector, value.second.first.right_eq]
    constructor
    · intro inside
      refine ⟨?_, inside.2⟩
      apply Arithmetic.le_of_mul_le_mul_right_direct (c := 1 - edge.fraction) ?_ edge.complement_positive
      rewrite [zero_mul, mul_comm (positionDeterminant first vector) (1 - edge.fraction)]
      exact inside.1
    · intro inside
      exact ⟨Arithmetic.mul_nonneg_direct edge.complement_positive.le inside.1, inside.2⟩
  have cachedLast : Plane.Sector.Contains value.first.second.left value.first.second.right vector ↔
      Plane.Sector.Contains middle ⟨-first.x, -first.y⟩ vector := by
    change (0 ≤ positionDeterminant value.first.second.left vector ∧
      0 < positionDeterminant vector value.first.second.right) ↔
        (0 ≤ positionDeterminant middle vector ∧ 0 < positionDeterminant vector ⟨-first.x, -first.y⟩)
    rewrite [terminal, value.first.second.left_eq]
    exact ⟨fun inside => ⟨inside.1, Arithmetic.pos_of_mul_pos_right_direct inside.2 edge.positive.le⟩,
      fun inside => ⟨inside.1, Arithmetic.mul_pos_direct edge.positive inside.2⟩⟩
  constructor
  · intro inside
    rcases original.mp inside with initial | terminal
    · exact .inr (cachedFirst.mpr initial)
    · exact .inl (cachedLast.mpr terminal)
  · intro inside
    rcases inside with terminal | initial
    · exact original.mpr (.inr (cachedLast.mp terminal))
    · exact original.mpr (.inl (cachedFirst.mp initial))

end Purelib.Geometry.Triangles.Metric.EdgeSplit

end
