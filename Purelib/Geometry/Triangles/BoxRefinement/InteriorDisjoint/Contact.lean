module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.SeparatingEdges
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Data.Rat.Interval.Intersection
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.Group.Basic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Affine
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Tactic.Ring

/-! # The actual zero-line boundary of weakly separated planar triangles -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (entry_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {edge : Canonical × Canonical} {first last face : CoordinateTriangle} {query : Point Rational}

/-- The actual supporting line value of an original cyclic triangle corner. -/
@[expose] public def cornerLevel (edge : Canonical × Canonical) (face : CoordinateTriangle) (slot : Fin 3) : Rational :=
  edgeSide edge (point (coordinateCorner face slot))

/-- The original closed barycentric weights of a query in the actual ordered planar triangle. -/
public abbrev ContactRow (face : CoordinateTriangle) (query : Point Rational) :=
  LiesOnTriangle.Weights query (point face.first) (point face.second) (point face.third)

/-- Read one original indexed coefficient of a planar contact row. -/
@[expose] public def ContactRow.weight (row : ContactRow face query) (slot : Fin 3) : Rational :=
  Fin.cases row.firstWeight (Fin.cases row.secondWeight (fun _ => row.thirdWeight)) slot

/-- The three original rational values add to their complete cyclically ordered finite sum. -/
private theorem sum_three (terms : Fin 3 → Rational) : sumFin terms = terms 0 + terms 1 + terms 2 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ]
  change terms 0 + (terms 1 + (terms 2 + 0)) = _
  ring1

/-- The retained contact coefficient is always nonnegative. -/
public theorem ContactRow.nonnegative (row : ContactRow face query) (slot : Fin 3) : 0 ≤ row.weight slot := by
  rcases Corner.cyclic_positions 0 slot with zero | one | two
  · exact zero.symm ▸ row.firstNonnegative
  · exact one.symm ▸ row.secondNonnegative
  · exact two.symm ▸ row.thirdNonnegative

/-- The original closed row is exactly normalized. -/
public theorem ContactRow.total (row : ContactRow face query) : sumFin row.weight = 1 :=
  (sum_three row.weight).trans row.normalized

/-- The original signed line value is the sum of the weighted original corner line values. -/
private theorem ContactRow.side_eq (row : ContactRow face query) (edge : Canonical × Canonical) :
    edgeSide edge query = sumFin (fun slot => row.weight slot * cornerLevel edge face slot) := by
  rw [sum_three]
  exact (congrArg (edgeSide edge) row.readback).symm.trans (edgeSide_combination edge row.normalized)

/-- The original signed line value has the same weak side as the three original corners. -/
private theorem ContactRow.nonnegative_side (row : ContactRow face query)
    (signs : ∀ slot, 0 ≤ cornerLevel edge face slot) : 0 ≤ edgeSide edge query := by
  rw [row.side_eq]
  exact weight_sum_nonnegative _ (fun slot => Arithmetic.mul_nonneg_direct (row.nonnegative slot) (signs slot))

/-- Negating each original line read negates the complete weighted sum. -/
private theorem ContactRow.negative_side_eq (row : ContactRow face query) (edge : Canonical × Canonical) :
    -edgeSide edge query = sumFin (fun slot => row.weight slot * -(cornerLevel edge face slot)) := by
  rw [row.side_eq, sum_three, sum_three]
  ring1

/-- A zero sum of nonnegative line contributions leaves no weight at an off-line corner. -/
private theorem weight_zero_of_sum_zero (row : ContactRow face query) (levels : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ levels slot) (zero : sumFin (fun slot => row.weight slot * levels slot) = 0)
    (slot : Fin 3) (off : levels slot ≠ 0) : row.weight slot = 0 := by
  let product := fun slot => row.weight slot * levels slot
  have positive := fun slot => Arithmetic.mul_nonneg_direct (row.nonnegative slot) (nonnegative slot)
  have bounded := entry_le_sum product positive slot
  change product slot ≤ sumFin product at bounded
  rw [zero] at bounded
  have cancels := Basic.le_antisymm _ _ bounded (positive slot)
  if active : row.weight slot = 0 then exact active
  else exact (Fraction.Field.mul_ne_zero_direct active off cancels).elim

/-- A normalized row with no weight on negative corners lies on the original closed inward side. -/
public theorem ContactRow.nonnegative_side_of_support (row : ContactRow face query)
    (supported : ∀ slot, cornerLevel edge face slot < 0 → row.weight slot = 0) :
    0 ≤ edgeSide edge query := by
  rw [row.side_eq]
  apply weight_sum_nonnegative
  intro slot
  if inward : 0 ≤ cornerLevel edge face slot then
    exact Arithmetic.mul_nonneg_direct (row.nonnegative slot) inward
  else
    rw [supported slot (Arithmetic.lt_of_not_ge_direct inward), zero_mul]

/-- An inward row of a wholly outward triangle has zero weight at every off-line corner.

The row is both inside the original inward halfspace and supported by
nonpositive original corner readings. Its level is zero and every
strictly negative corner contributes zero.
-/
public theorem ContactRow.zero_support_of_nonpositive_side (row : ContactRow face query)
    (signs : ∀ slot, cornerLevel edge face slot ≤ 0) (inward : 0 ≤ edgeSide edge query) :
    edgeSide edge query = 0 ∧ ∀ slot, cornerLevel edge face slot ≠ 0 → row.weight slot = 0 := by
  have negative (slot : Fin 3) : 0 ≤ -(cornerLevel edge face slot) := by
    simpa only [neg_zero] using Arithmetic.neg_le_neg_direct (signs slot)
  have opposed : 0 ≤ -edgeSide edge query := by
    rw [row.negative_side_eq]
    exact weight_sum_nonnegative _ (fun slot => Arithmetic.mul_nonneg_direct (row.nonnegative slot) (negative slot))
  have weak : edgeSide edge query ≤ 0 := by
    have neg := Arithmetic.neg_le_neg_direct opposed
    rwa [neg_neg, neg_zero] at neg
  have onLine := Basic.le_antisymm _ _ weak inward
  refine ⟨onLine, fun slot off => ?_⟩
  have lastZero : -edgeSide edge query = 0 := by rw [onLine, neg_zero]
  refine weight_zero_of_sum_zero row (fun slot => -(cornerLevel edge face slot)) negative
    ((row.negative_side_eq edge).symm.trans lastZero) slot (fun zero => off ?_)
  have same := congrArg Neg.neg zero
  rwa [neg_neg, neg_zero] at same

/-- Every closed intersection point lies on the checked line and uses only its zero corners on both original faces. -/
public theorem SeparatingEdge.closed_contact (separates : SeparatingEdge first last edge)
    (left : ContactRow first query) (right : ContactRow last query) :
    edgeSide edge query = 0 ∧
      (∀ slot, cornerLevel edge first slot ≠ 0 → left.weight slot = 0) ∧
      (∀ slot, cornerLevel edge last slot ≠ 0 → right.weight slot = 0) := by
  have firstSigns (slot : Fin 3) : 0 ≤ cornerLevel edge first slot := by
    rcases Corner.cyclic_positions 0 slot with zero | one | two
    · exact zero.symm ▸ separates.1.1
    · exact one.symm ▸ separates.1.2.1
    · exact two.symm ▸ separates.1.2.2
  have lastSigns (slot : Fin 3) : cornerLevel edge last slot ≤ 0 := by
    rcases Corner.cyclic_positions 0 slot with zero | one | two
    · exact zero.symm ▸ separates.2.2.1
    · exact one.symm ▸ separates.2.2.2.1
    · exact two.symm ▸ separates.2.2.2.2
  obtain ⟨onLine, supported⟩ := right.zero_support_of_nonpositive_side lastSigns
    (left.nonnegative_side firstSigns)
  exact ⟨onLine, fun slot off => weight_zero_of_sum_zero left (cornerLevel edge first) firstSigns
    ((left.side_eq edge).symm.trans onLine) slot off, supported⟩

set_option genInjectivity false in
/-- The zero-line original corners, in their exact cyclic positions. -/
public inductive LineSupport (face : CoordinateTriangle) (edge : Canonical × Canonical) where
  /-- No original corner belongs to the line. -/
  | empty (off : ∀ slot, cornerLevel edge face slot ≠ 0)
  /-- Only the indicated original corner belongs to the line. -/
  | corner (slot : Fin 3) (zero : cornerLevel edge face slot = 0)
      (only : ∀ other, other ≠ slot → cornerLevel edge face other ≠ 0)
  /-- Both ends of the indicated original directed edge belong to the line. -/
  | side (start : Fin 3) (zero : cornerLevel edge face start = 0)
      (nextZero : cornerLevel edge face (Corner.nextPosition start) = 0)
      (off : cornerLevel edge face (Corner.previousPosition start) ≠ 0)
  /-- All three original corners lie on the line. -/
  | whole (zero : ∀ slot, cornerLevel edge face slot = 0)

namespace LineSupport

/-- Inspect the original corner line values in their cyclic order, retaining every zero support case. -/
public def inspect (face : CoordinateTriangle) (edge : Canonical × Canonical) : LineSupport face edge := by
  match Check.check (fun slot => cornerLevel edge face slot ≠ 0) with
  | .valid off => exact .empty off
  | .invalid slot failed =>
    have zero : cornerLevel edge face slot = 0 := by
      if same : cornerLevel edge face slot = 0 then exact same else exact (failed same).elim
    if nextZero : cornerLevel edge face (Corner.nextPosition slot) = 0 then
      if previousZero : cornerLevel edge face (Corner.previousPosition slot) = 0 then
        exact .whole (fun other => by
          rcases Corner.cyclic_positions slot other with same | next | previous
          · exact same.symm ▸ zero
          · exact next.symm ▸ nextZero
          · exact previous.symm ▸ previousZero)
      else exact .side slot zero nextZero previousZero
    else if previousZero : cornerLevel edge face (Corner.previousPosition slot) = 0 then
      exact .side (Corner.previousPosition slot) previousZero (by rw [Corner.next_previous_position]; exact zero)
        (by rw [Corner.previous_previous_position]; exact nextZero)
    else
      exact .corner slot zero (fun other different => by
        rcases Corner.cyclic_positions slot other with same | next | previous
        · exact (different same).elim
        · exact next.symm ▸ nextZero
        · exact previous.symm ▸ previousZero)

/-- A closed row supported only on the line requires at least one original corner on that line. -/
public theorem nonempty_of_row (row : ContactRow face query)
    (supported : ∀ slot, cornerLevel edge face slot ≠ 0 → row.weight slot = 0) :
    ¬ ∀ slot, cornerLevel edge face slot ≠ 0 := by
  intro off
  have vanishes := sumFin_congr (fun slot => supported slot (off slot))
  have impossible : (1 : Rational) = 0 := row.total.symm.trans (vanishes.trans sumFin_zero)
  exact (by decide +kernel : (1 : Rational) ≠ 0) impossible

end LineSupport

/-- A checked weak separator has two different defining points. -/
public theorem SeparatingEdge.nonstationary (saved : SeparatingEdge first last edge) : edge.1 ≠ edge.2 := by
  intro same
  have vanishes (p : Point Rational) : edgeSide edge p = 0 := by
    unfold edgeSide Point.Determinant.positionDeterminant Point.Vector.displacement
    rw [same]
    ring1
  rcases saved.2.1 with a | b | c
  · exact a.ne' (vanishes _)
  · exact b.ne' (vanishes _)
  · exact c.ne' (vanishes _)

/-- Use a coordinate in which the retained line has nonzero displacement. -/
@[expose] public def lineCoordinate (edge : Canonical × Canonical) (p : Point Rational) : Rational :=
  if edge.1.re = edge.2.re then p.y else p.x

/-- The same line coordinate identifies exact equality of two points on the original line. -/
public theorem lineCoordinate_injective (nonstationary : edge.1 ≠ edge.2) (a b : Point Rational)
    (onA : edgeSide edge a = 0) (onB : edgeSide edge b = 0)
    (together : lineCoordinate edge a = lineCoordinate edge b) : a = b := by
  by_cases vertical : edge.1.re = edge.2.re
  · have dy : edge.2.im - edge.1.im ≠ 0 := fun zero =>
      nonstationary (Canonical.ext vertical (Purelib.Algebra.Group.eq_of_sub_eq_zero zero).symm)
    have along : a.y = b.y := by simpa only [lineCoordinate, ite_eq_left vertical] using together
    have across : (edge.2.im - edge.1.im) * (a.x - b.x) = 0 := by
      calc
        _ = edgeSide edge b - edgeSide edge a := by
          change _ = ((edge.2.re - edge.1.re) * (b.y - edge.1.im) -
            (b.x - edge.1.re) * (edge.2.im - edge.1.im)) -
            ((edge.2.re - edge.1.re) * (a.y - edge.1.im) -
            (a.x - edge.1.re) * (edge.2.im - edge.1.im))
          rw [vertical]
          ring1
        _ = _ := by rw [onA, onB]; ring1
    by_cases same : a.x = b.x
    · exact Point.ext same along
    · exact (Fraction.Field.mul_ne_zero_direct dy
        (fun zero => same (Purelib.Algebra.Group.eq_of_sub_eq_zero zero)) across).elim
  · have dx : edge.2.re - edge.1.re ≠ 0 := fun zero =>
      vertical (Purelib.Algebra.Group.eq_of_sub_eq_zero zero).symm
    have along : a.x = b.x := by simpa only [lineCoordinate, ite_eq_right vertical] using together
    have across : (edge.2.re - edge.1.re) * (a.y - b.y) = 0 := by
      calc
        _ = edgeSide edge a - edgeSide edge b := by
          change _ = ((edge.2.re - edge.1.re) * (a.y - edge.1.im) -
            (a.x - edge.1.re) * (edge.2.im - edge.1.im)) -
            ((edge.2.re - edge.1.re) * (b.y - edge.1.im) -
            (b.x - edge.1.re) * (edge.2.im - edge.1.im))
          rw [along]
          ring1
        _ = _ := by rw [onA, onB]; ring1
    by_cases same : a.y = b.y
    · exact Point.ext along same
    · exact (Fraction.Field.mul_ne_zero_direct dx
        (fun zero => same (Purelib.Algebra.Group.eq_of_sub_eq_zero zero)) across).elim

set_option genInjectivity false in
/-- The zero corners forming a point or one original directed side of a triangle. -/
public structure LineSpan (face : CoordinateTriangle) (edge : Canonical × Canonical) where
  /-- The original first endpoint occurrence. -/
  start : Fin 3
  /-- The original last endpoint occurrence. -/
  finish : Fin 3
  /-- The first endpoint lies on the line. -/
  firstZero : cornerLevel edge face start = 0
  /-- The last endpoint lies on the line. -/
  lastZero : cornerLevel edge face finish = 0
  /-- Only these original corners can have zero line value. -/
  off : ∀ i, i ≠ start → i ≠ finish → cornerLevel edge face i ≠ 0
  /-- The endpoints name one original corner or one unchanged cyclic edge. -/
  directed : finish = start ∨ finish = Corner.nextPosition start

namespace LineSupport

set_option genInjectivity false in
/-- The original support has no zero corners or is wholly on the line. -/
private inductive SpanObstruction (face : CoordinateTriangle) (edge : Canonical × Canonical) where
  /-- Every original corner is off the line. -/
  | empty (off : ∀ slot, cornerLevel edge face slot ≠ 0)
  /-- Every original corner is on the line. -/
  | whole (flat : ∀ slot, cornerLevel edge face slot = 0)

/-- Read an exact original corner or directed side, retaining either exceptional support. -/
private def readSpan : LineSupport face edge → Except (SpanObstruction face edge) (LineSpan face edge)
  | .corner slot zero only => .ok ⟨slot, slot, zero, zero, fun i off _ => only i off, .inl rfl⟩
  | .side start firstZero lastZero off =>
    .ok ⟨start, Corner.nextPosition start, firstZero, lastZero, fun i notStart notLast => by
      rcases Corner.cyclic_positions start i with same | next | previous
      · exact (notStart same).elim
      · exact (notLast next).elim
      · exact previous.symm ▸ off, .inr rfl⟩
  | .empty off => .error (.empty off)
  | .whole flat => .error (.whole flat)

end LineSupport

namespace LineSpan

/-- Project the retained corner or side to the original line coordinate interval. -/
@[expose] public def range (span : LineSpan face edge) : Interval :=
  let a := lineCoordinate edge (point (coordinateCorner face span.start))
  let b := lineCoordinate edge (point (coordinateCorner face span.finish))
  ⟨min a b, max a b, (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- The projected convex combination is the convex combination of the original projected coordinates. -/
private theorem ContactRow.coordinate_eq (row : ContactRow face query) (edge : Canonical × Canonical) :
    lineCoordinate edge query =
      sumFin (fun slot => row.weight slot * lineCoordinate edge (point (coordinateCorner face slot))) := by
  rw [sum_three]
  rw [show coordinateCorner face 0 = face.first from rfl,
    show coordinateCorner face 1 = face.second from rfl, show coordinateCorner face 2 = face.third from rfl]
  by_cases vertical : edge.1.re = edge.2.re
  · simp only [lineCoordinate, ite_eq_left vertical]
    exact congrArg Point.y row.readback.symm
  · simp only [lineCoordinate, ite_eq_right vertical]
    exact congrArg Point.x row.readback.symm

/-- Check scalar bounds term by term using the same three ordered coefficients. -/
private theorem sum_mono {a b : Fin 3 → Rational} (bounds : ∀ i, a i ≤ b i) : sumFin a ≤ sumFin b := by
  rw [sum_three, sum_three]
  exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (bounds 0) (bounds 1)) (bounds 2)

/-- Every closed row supported on this span projects into its exact interval. -/
public theorem contains_projection (span : LineSpan face edge) (row : ContactRow face query)
    (supported : ∀ slot, cornerLevel edge face slot ≠ 0 → row.weight slot = 0) :
    span.range.Contains (lineCoordinate edge query) := by
  let value := fun slot => lineCoordinate edge (point (coordinateCorner face slot))
  have consume (slot : Fin 3) :
      row.weight slot * span.range.lower ≤ row.weight slot * value slot ∧
      row.weight slot * value slot ≤ row.weight slot * span.range.upper := by
    have bound (inside : span.range.Contains (value slot)) :
        row.weight slot * span.range.lower ≤ row.weight slot * value slot ∧
        row.weight slot * value slot ≤ row.weight slot * span.range.upper :=
      ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 (row.nonnegative slot),
       Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (row.nonnegative slot)⟩
    by_cases start : slot = span.start
    · apply bound
      rw [start]
      exact ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    by_cases finish : slot = span.finish
    · apply bound
      rw [finish]
      exact ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩
    rw [supported slot (span.off slot start finish), zero_mul, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  have constant (amount : Rational) : sumFin (fun slot => row.weight slot * amount) = amount := by
    rw [sumFin_mul_right, row.total, one_mul]
  exact ⟨(constant _).symm.trans_le ((sum_mono (fun slot => (consume slot).1)).trans_eq
      (ContactRow.coordinate_eq row edge).symm),
    (ContactRow.coordinate_eq row edge).trans_le ((sum_mono (fun slot => (consume slot).2)).trans_eq (constant _))⟩

/-- Each original triangle corner has its original unit-weight membership. -/
private theorem corner_contains (face : CoordinateTriangle) (slot : Fin 3) :
    FaceContains face (point (coordinateCorner face slot)) := by
  rcases Corner.cyclic_positions 0 slot with zero | one | two
  · rw [zero, show coordinateCorner face 0 = face.first from rfl]
    exact LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide) (by decide)
      (Point.ext (by dsimp [Affine.affineCombinationThree]; ring1) (by dsimp [Affine.affineCombinationThree]; ring1))
  · rw [one, show coordinateCorner face (Corner.nextPosition 0) = face.second from rfl]
    exact LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide) (by decide)
      (Point.ext (by dsimp [Affine.affineCombinationThree]; ring1) (by dsimp [Affine.affineCombinationThree]; ring1))
  · rw [two, show coordinateCorner face (Corner.previousPosition 0) = face.third from rfl]
    exact LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide) (by decide)
      (Point.ext (by dsimp [Affine.affineCombinationThree]; ring1) (by dsimp [Affine.affineCombinationThree]; ring1))

/-- Every coordinate in the interval has a checked spatial point on the exact original span. -/
public def sample (span : LineSpan face edge) (value : Rational) (inside : span.range.Contains value) :
    {p : Point Rational // edgeSide edge p = 0 ∧ FaceContains face p ∧ lineCoordinate edge p = value} := by
  let a := point (coordinateCorner face span.start)
  let b := point (coordinateCorner face span.finish)
  let coordinate := lineCoordinate edge
  let clock := Interval.ConvexCombination.segmentParameter (coordinate a) (coordinate b) value
  have bounds := Interval.ConvexCombination.segmentParameter_bounds (coordinate a) (coordinate b) value inside
  have first : edgeSide edge a = 0 := span.firstZero
  have last : edgeSide edge b = 0 := span.lastZero
  let p := Affine.affineCombination (1 - clock) a clock b
  have same : p = Affine.affineCombinationThree (1 - clock) a clock b 0 b :=
    Point.ext (by unfold p Affine.affineCombination Affine.affineCombinationThree; ring1)
      (by unfold p Affine.affineCombination Affine.affineCombinationThree; ring1)
  refine ⟨p, ?_, LiesOnTriangle.segment clock bounds.1 bounds.2
    (corner_contains face span.start) (corner_contains face span.finish), ?_⟩
  · rw [same, edgeSide_combination edge (by ring1), first, last]
    ring1
  · have link : coordinate p = (1 - clock) * coordinate a + clock * coordinate b := by
      unfold coordinate lineCoordinate p
      split <;> rfl
    calc
      _ = coordinate a + clock * (coordinate b - coordinate a) := link.trans (by ring1)
      _ = value := Interval.ConvexCombination.segmentParameter_interpolates (coordinate a) (coordinate b) value inside

/-- Two exact intervals overlapping at the same line coordinate have a genuine common closed point. -/
public def sharedAt (left : LineSpan first edge) (right : LineSpan last edge) (regular : edge.1 ≠ edge.2)
    (value : Rational) (inLeft : left.range.Contains value) (inRight : right.range.Contains value) :
    {p : Point Rational // FaceContains first p ∧ FaceContains last p ∧ lineCoordinate edge p = value} :=
  let a := left.sample value inLeft
  let b := right.sample value inRight
  let same := lineCoordinate_injective regular a.val b.val a.property.1 b.property.1
    (a.property.2.2.trans b.property.2.2.symm)
  ⟨a.val, a.property.2.1, same.symm ▸ b.property.2.1, a.property.2.2⟩

/-- An actual common closed query projects into both original zero supports. -/
public theorem sharedProjection (left : LineSpan first edge) (right : LineSpan last edge)
    (separates : SeparatingEdge first last edge) (a : ContactRow first query) (b : ContactRow last query) :
    left.range.Contains (lineCoordinate edge query) ∧ right.range.Contains (lineCoordinate edge query) :=
  let supported := separates.closed_contact a b
  ⟨left.contains_projection a supported.2.1, right.contains_projection b supported.2.2⟩

end LineSpan

namespace LineSpan

variable {left : LineSpan first edge} {right : LineSpan last edge}

set_option genInjectivity false in
/-- The actual closed intersection of the two checked line spans. -/
public structure Intersection (left : LineSpan first edge) (right : LineSpan last edge) where
  /-- The two retained spans meet in the line coordinate. -/
  overlaps : left.range.Overlaps right.range
  /-- The exact common interval read in the original separator coordinate. -/
  range : Interval
  /-- The cached interval is the actual intersection of both original spans. -/
  range_eq : range = left.range.intersect right.range overlaps

namespace Intersection

/-- Every scalar in the actual intersection identifies a genuine common point. -/
public def pointAt (saved : Intersection left right) (regular : edge.1 ≠ edge.2) (value : Rational)
    (inside : saved.range.Contains value) :
    {p : Point Rational // FaceContains first p ∧ FaceContains last p ∧ lineCoordinate edge p = value} :=
  let both := (Interval.intersect_contains_iff left.range right.range saved.overlaps value).mp
    (saved.range_eq ▸ inside)
  left.sharedAt right regular value both.1 both.2

/-- Every actual common closed query projects into the cached intersection. -/
public theorem contains (saved : Intersection left right) (separates : SeparatingEdge first last edge)
    (a : ContactRow first query) (b : ContactRow last query) : saved.range.Contains (lineCoordinate edge query) :=
  saved.range_eq.symm ▸ (Interval.intersect_contains_iff left.range right.range saved.overlaps
    (lineCoordinate edge query)).mpr (left.sharedProjection right separates a b)

end Intersection

/-- The exact line coordinate belongs to one of the two retained original endpoints. -/
@[expose] public def HasEndpoint (span : LineSpan face edge) (value : Rational) : Prop :=
  lineCoordinate edge (point (coordinateCorner face span.start)) = value ∨
    lineCoordinate edge (point (coordinateCorner face span.finish)) = value

/-- Retain an original span endpoint at the specified coordinate, or both exact endpoint exclusions. -/
private def endpoint (span : LineSpan face edge) (value : Rational) :
    Except (PLift (¬ span.HasEndpoint value)) {slot : Fin 3 //
      (slot = span.start ∨ slot = span.finish) ∧ lineCoordinate edge (point (coordinateCorner face slot)) = value} :=
  if first : lineCoordinate edge (point (coordinateCorner face span.start)) = value then
    .ok ⟨span.start, .inl rfl, first⟩
  else if last : lineCoordinate edge (point (coordinateCorner face span.finish)) = value then
    .ok ⟨span.finish, .inr rfl, last⟩
  else .error ⟨fun h => h.elim first last⟩

/-- A retained endpoint occurrence of one span lies on the actual supporting line. -/
private theorem endpoint_level (span : LineSpan face edge) (slot : Fin 3)
    (ends : slot = span.start ∨ slot = span.finish) : cornerLevel edge face slot = 0 :=
  ends.elim (fun same => same.symm ▸ span.firstZero) (fun same => same.symm ▸ span.lastZero)

/-- The actual zero spans are entire reversed original directed sides with exactly coincident endpoints. -/
@[expose] public def ReverseSides (left : LineSpan first edge) (right : LineSpan last edge) : Prop :=
  left.finish = Corner.nextPosition left.start ∧ right.finish = Corner.nextPosition right.start ∧
    coordinateCorner first left.start = coordinateCorner last right.finish ∧
    coordinateCorner first left.finish = coordinateCorner last right.start

set_option genInjectivity false in
/-- Exact finite intersection of two zero spans, retaining original corner and side slots. -/
public inductive Comparison (left : LineSpan first edge) (right : LineSpan last edge) where
  /-- No line coordinate lies in both original spans. -/
  | disjoint (noOverlap : ¬ left.range.Overlaps right.range)
  /-- The single genuine common point is an original corner on both sides. -/
  | corner (common : Intersection left right) (singleton : common.range.lower = common.range.upper)
      (firstSlot lastSlot : Fin 3)
      (firstEnd : firstSlot = left.start ∨ firstSlot = left.finish)
      (lastEnd : lastSlot = right.start ∨ lastSlot = right.finish)
      (firstRead : lineCoordinate edge (point (coordinateCorner first firstSlot)) = common.range.lower)
      (same : coordinateCorner first firstSlot = coordinateCorner last lastSlot)
  /-- The overlap has positive length and consists of both full opposite directed sides. -/
  | side (common : Intersection left right) (interior : common.range.lower < common.range.upper)
      (paired : ReverseSides left right)
  /-- The single common point lies away from an original endpoint on at least one side. -/
  | junction (common : Intersection left right) (singleton : common.range.lower = common.range.upper)
      (onFirst : Bool) (offEnd : ¬ if onFirst then left.HasEndpoint common.range.lower
        else right.HasEndpoint common.range.lower)
  /-- There is a positive-length intersection without a full oppositely directed original side pair. -/
  | unpaired (common : Intersection left right) (interior : common.range.lower < common.range.upper)
      (failed : ¬ ReverseSides left right)

/-- Compare actual span intervals and retain original endpoint occurrences on success. -/
public def compare (left : LineSpan first edge) (right : LineSpan last edge) (regular : edge.1 ≠ edge.2) :
    Comparison left right := by
  let a := left.range
  let b := right.range
  if overlaps : a.Overlaps b then
    let common : Intersection left right := ⟨overlaps, a.intersect b overlaps, rfl⟩
    if singleton : common.range.lower = common.range.upper then
      match left.endpoint common.range.lower, right.endpoint common.range.lower with
      | .ok firstEnd, .ok lastEnd =>
        have same := lineCoordinate_injective regular _ _
          (left.endpoint_level firstEnd.val firstEnd.property.1)
          (right.endpoint_level lastEnd.val lastEnd.property.1)
          (firstEnd.property.2.trans lastEnd.property.2.symm)
        exact .corner common singleton firstEnd.val lastEnd.val firstEnd.property.1 lastEnd.property.1
          firstEnd.property.2 (Canonical.ext (congrArg Point.x same) (congrArg Point.y same))
      | .error off, _ => exact .junction common singleton true off.down
      | .ok _, .error off => exact .junction common singleton false off.down
    else
      have interior : common.range.lower < common.range.upper :=
        ⟨common.range.valid, fun reverse => singleton (Basic.le_antisymm _ _ common.range.valid reverse)⟩
      letI : Decidable (ReverseSides left right) := by unfold ReverseSides; infer_instance
      if paired : ReverseSides left right then exact .side common interior paired
      else exact .unpaired common interior paired
  else exact .disjoint overlaps

/-- An actual singleton overlap contains only the named original common corner. -/
public theorem singleton_point_eq (left : LineSpan first edge) (right : LineSpan last edge)
    (separates : SeparatingEdge first last edge) (common : Intersection left right)
    (singleton : common.range.lower = common.range.upper)
    (slot : Fin 3) (endpoint : slot = left.start ∨ slot = left.finish)
    (reads : lineCoordinate edge (point (coordinateCorner first slot)) = common.range.lower)
    (a : ContactRow first query) (b : ContactRow last query) :
    query = point (coordinateCorner first slot) := by
  have inside := common.contains separates a b
  have same : lineCoordinate edge query = common.range.lower := Basic.le_antisymm _ _
    (inside.2.trans_eq singleton.symm) inside.1
  exact lineCoordinate_injective separates.nonstationary _ _ (separates.closed_contact a b).1
    (left.endpoint_level slot endpoint) (same.trans reads.symm)

end LineSpan

set_option genInjectivity false in
/-- Inspect the original finite zero supports and their exact common closed interval. -/
public inductive BoundaryContact (first last : CoordinateTriangle) (edge : Canonical × Canonical) where
  /-- A triangle has no zero corner. There is no closed query on both original triangles. -/
  | empty (onFirst : Bool) (off : ∀ slot, cornerLevel edge (if onFirst then first else last) slot ≠ 0)
  /-- An original triangle is wholly on the line, leaving a degenerate support. -/
  | degenerate (onFirst : Bool) (flat : ∀ slot, cornerLevel edge (if onFirst then first else last) slot = 0)
  /-- Both original zero spans are retained alongside their checked exact intersection. -/
  | spans (left : LineSpan first edge) (right : LineSpan last edge) (compared : LineSpan.Comparison left right)

/-- Read and compare the exact boundary contact across an actual checked weak separator. -/
public def SeparatingEdge.inspectBoundary (saved : SeparatingEdge first last edge) : BoundaryContact first last edge :=
  match (LineSupport.inspect first edge).readSpan, (LineSupport.inspect last edge).readSpan with
  | .error (.empty off), _ => .empty true off
  | _, .error (.empty off) => .empty false off
  | .error (.whole flat), _ => .degenerate true flat
  | _, .error (.whole flat) => .degenerate false flat
  | .ok left, .ok right => .spans left right (left.compare right saved.nonstationary)

/-- A closed query in both faces contradicts either actual empty support. -/
public theorem SeparatingEdge.noContact_of_empty (saved : SeparatingEdge first last edge)
    (onFirst : Bool) (off : ∀ slot, cornerLevel edge (if onFirst then first else last) slot ≠ 0)
    (a : ContactRow first query) (b : ContactRow last query) : False := by
  have support := saved.closed_contact a b
  cases onFirst
  · exact LineSupport.nonempty_of_row b support.2.2 off
  · exact LineSupport.nonempty_of_row a support.2.1 off

/-- A closed query in both faces contradicts disjoint projected intervals of their actual zero supports. -/
public theorem SeparatingEdge.noContact_of_disjoint (saved : SeparatingEdge first last edge)
    (left : LineSpan first edge) (right : LineSpan last edge)
    (disjoint : ¬ left.range.Overlaps right.range) (a : ContactRow first query) (b : ContactRow last query) : False :=
  let both := left.sharedProjection right saved a b
  disjoint (Interval.overlaps_of_common both.1 both.2)

/-- A checked completed pair inspects its own original separator without re-running line selection. -/
public def SeparationPair.inspectBoundary {count : Nat} {faces : Fin count → CoordinateTriangle}
    {first last : Fin count} (pair : SeparationPair faces first last) (checked : pair.Complete)
    (distinct : first ≠ last) :
    BoundaryContact (faces first) (faces last)
      ((separatingCandidates (faces first) (faces last)).get (pair.lineIndex checked distinct).val) :=
  (pair.lineIndex checked distinct).property.inspectBoundary

end Purelib.Geometry.Triangles.BoxRefinement
