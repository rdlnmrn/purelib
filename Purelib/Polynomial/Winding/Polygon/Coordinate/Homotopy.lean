module
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rational.Polygon.Boundary
public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Geometry.Rational.Polygon.Collar

public import Purelib.Polynomial.Winding.Polygon.Coordinate
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-!
# Winding during disjoint finite query moves

A retained query segment and an original polygon edge sweep a difference
parallelogram. Its two triangles exclude zero when the original segments
are disjoint. Their exact index sums give endpoint connector corrections,
which telescope on the same original closed edge word.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr ofFn_succ)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon.Basic (segmentRaw_reverse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

universe u v

/-- A query segment disjoint from the original edge changes its index by its two endpoint connector indices.

Both triangles of the same swept difference parallelogram exclude zero.
Their original index sums vanish in either orientation, including zero
area. The diagonal cancels and the endpoint connector order is retained.
-/
theorem segment_winding_query_difference (first last queryFirst queryLast : Canonical)
    (disjoint : ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
        line first (last - first) sourceTime ≠ line queryFirst (queryLast - queryFirst) queryTime) :
    (Path.Segment.segment (Translated.translatedCoordinate queryLast) first last).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate queryFirst) first last).doubledWinding +
        (Path.Segment.segment coordinatePolynomial (last - queryFirst) (last - queryLast)).doubledWinding -
        (Path.Segment.segment coordinatePolynomial (first - queryFirst) (first - queryLast)).doubledWinding := by
  let a := first - queryFirst
  let b := last - queryFirst
  let c := last - queryLast
  let d := first - queryLast
  have outside := Triangle.difference_triangles_outside first last queryFirst queryLast disjoint
  have firstZero := triangle_winding_zero_of_outside a b c outside.1
  have lastZero := triangle_winding_zero_of_outside a c d outside.2
  have total := (congrArg₂ (fun x y : Int => x + y) firstZero lastZero).trans (by decide : (0 : Int) + 0 = 0)
  rewrite [segmentRaw_reverse coordinatePolynomial a c, segmentRaw_reverse coordinatePolynomial d c,
    segmentRaw_reverse coordinatePolynomial a d] at total
  rewrite [segment_winding_translated queryLast first last, segment_winding_translated queryFirst first last]
  change (Path.Segment.segment coordinatePolynomial d c).doubledWinding =
    (Path.Segment.segment coordinatePolynomial a b).doubledWinding +
      (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
      (Path.Segment.segment coordinatePolynomial a d).doubledWinding
  calc
    _ = ((Path.Segment.segment coordinatePolynomial a b).doubledWinding +
        (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
        (Path.Segment.segment coordinatePolynomial a d).doubledWinding) -
      (((Path.Segment.segment coordinatePolynomial a b).doubledWinding +
          (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
          (Path.Segment.segment coordinatePolynomial a c).doubledWinding) +
        ((Path.Segment.segment coordinatePolynomial a c).doubledWinding -
          (Path.Segment.segment coordinatePolynomial d c).doubledWinding -
          (Path.Segment.segment coordinatePolynomial a d).doubledWinding)) := by ring1
    _ = _ := by
      simp only [-eq_self, -iff_self, Int.sub_eq_add_neg]
      rewrite [total]
      ring1

/-- Crossing an original strict interior edge point adds four to its endpoint-connector winding correction.

The symmetric query pair retains the original bounded line parameter.
The two swept triangles read four and zero off their shared diagonal, or
two each on it. Their diagonal indices cancel, preserving the original
segment, both endpoint connectors and exact crossing correction four.
-/
theorem segment_winding_query_crossing_difference (first last queryFirst queryLast : Canonical)
    (parameter : Fraction.Rational) (interior : 0 < parameter ∧ parameter < 1)
    (centered : queryFirst + queryLast =
      line first (last - first) parameter + line first (last - first) parameter)
    (left : 0 < Triangle.determinant first last queryLast) :
    (Path.Segment.segment (Translated.translatedCoordinate queryLast) first last).doubledWinding =
      (Path.Segment.segment (Translated.translatedCoordinate queryFirst) first last).doubledWinding +
        (Path.Segment.segment coordinatePolynomial (last - queryFirst) (last - queryLast)).doubledWinding -
        (Path.Segment.segment coordinatePolynomial (first - queryFirst) (first - queryLast)).doubledWinding + 4 := by
  let a := first - queryFirst
  let b := last - queryFirst
  let c := last - queryLast
  let d := first - queryLast
  have readings := Triangle.symmetric_difference_readings first last queryFirst queryLast parameter centered
  have firstPositive : 0 < Triangle.determinant c b 0 :=
    (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 2)
        (Arithmetic.sub_pos_direct interior.2)) left).trans_eq readings.2.2.1.symm
  have secondPositive : 0 < Triangle.determinant b a 0 := left.trans_eq readings.2.2.2.1.symm
  have thirdPositive : 0 < Triangle.determinant a d 0 :=
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 2) interior.1)
      left).trans_eq readings.2.2.2.2.1.symm
  have fourthPositive : 0 < Triangle.determinant d c 0 := left.trans_eq readings.2.2.2.2.2.symm
  have zero_mixed (start middle finish : Canonical)
      (negative : Triangle.determinant start middle 0 < 0)
      (middlePositive : 0 < Triangle.determinant middle finish 0)
      (lastPositive : 0 < Triangle.determinant finish start 0) :
      (Path.Segment.segment coordinatePolynomial start middle).doubledWinding +
        (Path.Segment.segment coordinatePolynomial middle finish).doubledWinding +
        (Path.Segment.segment coordinatePolynomial finish start).doubledWinding = 0 := by
    have formula := triangle_winding_of_nonzero_sides start middle finish negative.ne
      middlePositive.ne' lastPositive.ne'
    have notPositive : ¬(0 < Triangle.determinant start middle 0 ∧
        0 < Triangle.determinant middle finish 0 ∧ 0 < Triangle.determinant finish start 0) :=
      fun allPositive => negative.not_ge allPositive.1.1
    have notNegative : ¬(Triangle.determinant start middle 0 < 0 ∧
        Triangle.determinant middle finish 0 < 0 ∧ Triangle.determinant finish start 0 < 0) :=
      fun allNegative => middlePositive.not_ge allNegative.2.1.1
    rewrite [ite_eq_right notPositive, ite_eq_right notNegative] at formula
    exact formula
  have total : ((Path.Segment.segment coordinatePolynomial a c).doubledWinding +
        (Path.Segment.segment coordinatePolynomial c b).doubledWinding +
        (Path.Segment.segment coordinatePolynomial b a).doubledWinding) +
      ((Path.Segment.segment coordinatePolynomial c a).doubledWinding +
        (Path.Segment.segment coordinatePolynomial a d).doubledWinding +
        (Path.Segment.segment coordinatePolynomial d c).doubledWinding) = 4 := by
    rcases lt_trichotomy ((2 * parameter - 1) * Triangle.determinant first last queryLast) 0 with
      negative | zero | positive
    · have firstZero := zero_mixed a c b (readings.1.trans_lt negative) firstPositive secondPositive
      have reversedPositive : 0 < -((2 * parameter - 1) * Triangle.determinant first last queryLast) :=
        (Arithmetic.sub_pos_direct negative).trans_eq (by ring1)
      have lastFour := triangle_winding_four c a d
        (reversedPositive.trans_eq readings.2.1.symm) thirdPositive fourthPositive
      exact (congrArg₂ (fun x y : Int => x + y) firstZero lastFour).trans (by decide : (0 : Int) + 4 = 4)
    · have reversedZero : Triangle.determinant c a 0 = 0 := by
        rewrite [readings.2.1, zero]
        ring1
      have firstTwo := triangle_winding_two a c b (readings.1.trans zero) firstPositive secondPositive
      have lastTwo := triangle_winding_two c a d reversedZero thirdPositive fourthPositive
      exact (congrArg₂ (fun x y : Int => x + y) firstTwo lastTwo).trans (by decide : (2 : Int) + 2 = 4)
    · have firstFour := triangle_winding_four a c b
        (positive.trans_eq readings.1.symm) firstPositive secondPositive
      have reversedNegative : -((2 * parameter - 1) * Triangle.determinant first last queryLast) < 0 :=
        (Arithmetic.neg_lt_neg_direct positive).trans_eq (by ring1)
      have lastZero := zero_mixed c a d (readings.2.1.trans_lt reversedNegative) thirdPositive fourthPositive
      exact (congrArg₂ (fun x y : Int => x + y) firstFour lastZero).trans (by decide : (4 : Int) + 0 = 4)
  rewrite [segmentRaw_reverse coordinatePolynomial a c, segmentRaw_reverse coordinatePolynomial b c,
    segmentRaw_reverse coordinatePolynomial a b] at total
  rewrite [segment_winding_translated queryLast first last, segment_winding_translated queryFirst first last]
  change (Path.Segment.segment coordinatePolynomial d c).doubledWinding =
    (Path.Segment.segment coordinatePolynomial a b).doubledWinding +
      (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
      (Path.Segment.segment coordinatePolynomial a d).doubledWinding + 4
  calc
    _ = ((Path.Segment.segment coordinatePolynomial a b).doubledWinding +
        (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
        (Path.Segment.segment coordinatePolynomial a d).doubledWinding) +
      (((Path.Segment.segment coordinatePolynomial a c).doubledWinding -
          (Path.Segment.segment coordinatePolynomial b c).doubledWinding -
          (Path.Segment.segment coordinatePolynomial a b).doubledWinding) +
        (-(Path.Segment.segment coordinatePolynomial a c).doubledWinding +
          (Path.Segment.segment coordinatePolynomial a d).doubledWinding +
          (Path.Segment.segment coordinatePolynomial d c).doubledWinding)) := by ring1
    _ = _ := by
      simp only [-eq_self, -iff_self, Int.sub_eq_add_neg]
      rewrite [total]
      rfl

/-- The original edge list has zero total correction when every retained occurrence has correction zero. -/
private theorem zero_correction_sum {Edge : Type v} (edges : List Edge) :
    (edges.map fun _ => (0 : Int)).sum = 0 := by
  induction edges with
  | nil => rfl
  | cons head remaining previous =>
      change 0 + (remaining.map fun _ => (0 : Int)).sum = 0
      rewrite [previous]
      rfl

/-- Original endpoint connectors telescope while retaining the complete ordered edge-correction sum.

The same structural endpoint path supplies every cancellation. Each
original edge keeps its supplied scalar correction, including repeated
labels and zero corrections; no path or correction bank is reconstructed.
-/
private theorem pathSum_difference_of_edges
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (coordinates : Vertex → Canonical) (queryFirst queryLast : Canonical) (correction : Edge → Int)
    (edgeDifference : ∀ edge ∈ edges,
      (Path.Segment.segment (Translated.translatedCoordinate queryLast)
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding =
        (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
          (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding +
          (Path.Segment.segment coordinatePolynomial (coordinates (edgeFinish edge) - queryFirst)
            (coordinates (edgeFinish edge) - queryLast)).doubledWinding -
          (Path.Segment.segment coordinatePolynomial (coordinates (edgeStart edge) - queryFirst)
            (coordinates (edgeStart edge) - queryLast)).doubledWinding + correction edge) :
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum =
      (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum +
        (Path.Segment.segment coordinatePolynomial (coordinates last - queryFirst)
          (coordinates last - queryLast)).doubledWinding -
        (Path.Segment.segment coordinatePolynomial (coordinates first - queryFirst)
          (coordinates first - queryLast)).doubledWinding + (edges.map correction).sum := by
  revert edgeDifference
  induction path with
  | nil vertex =>
      intro _
      change 0 = 0 + _ - _ + 0
      ring1
  | @cons edge remaining finish tail previous =>
      intro edgeDifference
      have localReading := edgeDifference edge List.mem_cons_self
      have tailReading := previous (fun next member => edgeDifference next (List.mem_cons_of_mem edge member))
      change (Path.Segment.segment (Translated.translatedCoordinate queryLast)
          (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding +
        (remaining.map fun next => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
          (coordinates (edgeStart next)) (coordinates (edgeFinish next))).doubledWinding).sum =
        ((Path.Segment.segment (Translated.translatedCoordinate queryFirst)
            (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding +
          (remaining.map fun next => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
            (coordinates (edgeStart next)) (coordinates (edgeFinish next))).doubledWinding).sum) +
          (Path.Segment.segment coordinatePolynomial (coordinates finish - queryFirst)
            (coordinates finish - queryLast)).doubledWinding -
          (Path.Segment.segment coordinatePolynomial (coordinates (edgeStart edge) - queryFirst)
            (coordinates (edgeStart edge) - queryLast)).doubledWinding +
          (correction edge + (remaining.map correction).sum)
      rewrite [localReading, tailReading]
      ring1

/-- Moving a query off every original edge retains just the two uncancelled endpoint connector indices.

Structural induction follows the exact original endpoint path. Each
edge keeps its original source, target and order, and each intermediate
connector cancels against that same retained vertex's next occurrence.
-/
theorem pathSum_query_difference
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges first last)
    (coordinates : Vertex → Canonical) (queryFirst queryLast : Canonical)
    (disjoint : ∀ edge ∈ edges, ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
        line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) sourceTime ≠
          line queryFirst (queryLast - queryFirst) queryTime) :
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum =
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum +
      (Path.Segment.segment coordinatePolynomial (coordinates last - queryFirst)
        (coordinates last - queryLast)).doubledWinding -
      (Path.Segment.segment coordinatePolynomial (coordinates first - queryFirst)
        (coordinates first - queryLast)).doubledWinding := by
  have compared := pathSum_difference_of_edges path coordinates queryFirst queryLast (fun _ => (0 : Int)) (by
    intro edge member
    exact (segment_winding_query_difference (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))
      queryFirst queryLast (disjoint edge member)).trans (by ring1))
  rewrite [zero_correction_sum] at compared
  exact compared.trans (by ring1)

/-- A query segment disjoint from an original closed boundary preserves its complete winding.

The same original endpoint path closes at the same retained anchor. Its
endpoint connector is therefore identical at both ends and cancels. No
small displacement, clearance budget, orientation or nonstationary edge
condition is supplied.
-/
theorem pathSum_eq_of_query_segment
    {Vertex : Type u} {Edge : Type v} {edgeStart edgeFinish : Edge → Vertex}
    {edges : List Edge} {anchor : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges anchor anchor)
    (coordinates : Vertex → Canonical) (queryFirst queryLast : Canonical)
    (disjoint : ∀ edge ∈ edges, ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
        line (coordinates (edgeStart edge)) (coordinates (edgeFinish edge) - coordinates (edgeStart edge)) sourceTime ≠
          line queryFirst (queryLast - queryFirst) queryTime) :
    (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum =
      (edges.map fun edge => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (coordinates (edgeStart edge)) (coordinates (edgeFinish edge))).doubledWinding).sum :=
  (pathSum_query_difference path coordinates queryFirst queryLast disjoint).trans (by ring1)

/-- A retained boundary clearance preserves its original cyclic winding for every query in that ball.

The same bounded edge spine supplies its original closed endpoint path.
The retained geometric floor excludes each query-segment crossing; the
exact endpoint connector law then cancels on that same cyclic word.
-/
theorem cyclicSum_eq_of_nearby {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (first last : Canonical)
    (prepared : Boundary.Clearance positive coordinates first)
    (close : Norm.Basic.normSq (last - first) < prepared.val) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate last)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate first)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum := by
  have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates first last (by
    intro edge _member sourceTime queryTime sourceUnit queryUnit
    exact prepared.disjoint_segment last close edge sourceTime queryTime sourceUnit queryUnit)
  rewrite [map_ofFn, map_ofFn] at compared
  exact compared

/-- Queries in the same incident side sectors retain the original cyclic winding near a vertex.

The retained vertex clearance excludes every nonincident original edge.
For each of the two incident edges, the two query readings have the same
strict sign, so their whole chord misses its supporting line. Convex and
reflex corners use the same original bounded edges and independent parameters.
-/
theorem cyclicSum_eq_of_vertex_sides {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (vertex : Fin count) (first last : Canonical)
    (prepared : Boundary.Clearance positive coordinates (coordinates vertex)
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor positive edge ≠ vertex)))
    (firstClose : Norm.Basic.normSq (first - coordinates vertex) < prepared.val)
    (lastClose : Norm.Basic.normSq (last - coordinates vertex) < prepared.val)
    (incoming : Triangle.SameSide (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) first last)
    (outgoing : Triangle.SameSide (coordinates vertex)
      (coordinates (Successor.cyclicSuccessor positive vertex)) first last) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate last)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate first)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum := by
  have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates first last (by
    intro edge _member sourceTime queryTime sourceUnit queryUnit
    by_cases atSource : edge = vertex
    · subst edge
      exact outgoing.disjoint sourceTime queryTime queryUnit
    · by_cases atTarget : Successor.cyclicSuccessor positive edge = vertex
      · have original := congrArg (Predecessor.cyclicPredecessor positive) atTarget
        rewrite [Successor.predecessor_successor] at original
        change Boundary.point positive coordinates edge sourceTime ≠ line first (last - first) queryTime
        unfold Boundary.point
        rewrite [atTarget, original]
        exact incoming.disjoint sourceTime queryTime queryUnit
      · exact prepared.disjoint_chord first last firstClose lastClose edge
          (decide_eq_true ⟨atSource, atTarget⟩) sourceTime queryTime sourceUnit queryUnit)
  rewrite [map_ofFn, map_ofFn] at compared
  exact compared

/-- Two paid corner-query pairs have the same left and the same right cyclic winding.

Both pairs retain the same original vertex and its nonincident clearance.
Their two positive incident readings connect the left queries, and their
two negative readings connect the right queries. The chosen common
forward directions and numerical offsets may differ.
-/
theorem cyclicSum_cornerQueries_eq {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (vertex : Fin count)
    (prepared : Boundary.Clearance positive coordinates (coordinates vertex)
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor positive edge ≠ vertex)))
    (first last : Collar.CornerQueries (coordinates (Predecessor.cyclicPredecessor positive vertex))
      (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)) prepared.val) :
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate last.val.2)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
        (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate first.val.2)
          (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) ∧
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate last.val.1)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
        (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate first.val.1)
          (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) := by
  rcases first.property with ⟨_firstCentered, firstLeftIncoming, firstLeftOutgoing,
    firstRightIncoming, firstRightOutgoing, firstRightClose, firstLeftClose⟩
  rcases last.property with ⟨_lastCentered, lastLeftIncoming, lastLeftOutgoing,
    lastRightIncoming, lastRightOutgoing, lastRightClose, lastLeftClose⟩
  change 0 < Triangle.determinant (coordinates (Predecessor.cyclicPredecessor positive vertex))
    (coordinates vertex) first.val.2 at firstLeftIncoming
  change 0 < Triangle.determinant (coordinates vertex)
    (coordinates (Successor.cyclicSuccessor positive vertex)) first.val.2 at firstLeftOutgoing
  change Triangle.determinant (coordinates (Predecessor.cyclicPredecessor positive vertex))
    (coordinates vertex) first.val.1 < 0 at firstRightIncoming
  change Triangle.determinant (coordinates vertex)
    (coordinates (Successor.cyclicSuccessor positive vertex)) first.val.1 < 0 at firstRightOutgoing
  change 0 < Triangle.determinant (coordinates (Predecessor.cyclicPredecessor positive vertex))
    (coordinates vertex) last.val.2 at lastLeftIncoming
  change 0 < Triangle.determinant (coordinates vertex)
    (coordinates (Successor.cyclicSuccessor positive vertex)) last.val.2 at lastLeftOutgoing
  change Triangle.determinant (coordinates (Predecessor.cyclicPredecessor positive vertex))
    (coordinates vertex) last.val.1 < 0 at lastRightIncoming
  change Triangle.determinant (coordinates vertex)
    (coordinates (Successor.cyclicSuccessor positive vertex)) last.val.1 < 0 at lastRightOutgoing
  exact ⟨cyclicSum_eq_of_vertex_sides positive coordinates vertex first.val.2 last.val.2 prepared
      firstLeftClose lastLeftClose (.inl ⟨firstLeftIncoming, lastLeftIncoming⟩)
      (.inl ⟨firstLeftOutgoing, lastLeftOutgoing⟩),
    cyclicSum_eq_of_vertex_sides positive coordinates vertex first.val.1 last.val.1 prepared
      firstRightClose lastRightClose (.inr ⟨firstRightIncoming, lastRightIncoming⟩)
      (.inr ⟨firstRightOutgoing, lastRightOutgoing⟩)⟩

/-- Apartness from the original finite boundary computes a positive neighborhood of constant cyclic winding.

The executable geometric constructor supplies the displayed squared-radius
floor internally. Every query satisfying that single numerical comparison
retains the same original edge order, principal endpoints and complete sum.
-/
theorem cyclicSum_locally_constant {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (center : Canonical)
    (apart : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point positive coordinates edge time ≠ center) :
    ∃ bound : Fraction.Rational, 0 < bound ∧ ∀ query : Canonical,
      Norm.Basic.normSq (query - center) < bound →
        (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
          (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate center)
            (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum := by
  let prepared := Boundary.clearance positive coordinates center apart
  exact ⟨prepared.val, prepared.property.1, fun query close =>
    cyclicSum_eq_of_nearby positive coordinates center query prepared close⟩

/-- A stored vertex word retains its exact anchored winding throughout the same computed query neighborhood.

The original structural boundary is transported through its ordered cyclic
edge table. Every label, closing occurrence and coordinate reading is kept,
so the retained clearance is consumed without constructing another word.
-/
theorem vertexWordSum_eq_of_nearby {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (first last : Canonical)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index)) first)
    (close : Norm.Basic.normSq (last - first) < prepared.val) :
    ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate last)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate first)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  have compared := cyclicSum_eq_of_nearby (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) first last prepared close
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
  exact compared

/-- Same-sector queries near an original vertex preserve the exact anchored boundary-word winding.

The retained vertex floor and both incident side readings refer to the
same bounded occurrences of the supplied word. The cyclic transport
therefore keeps every original label and its closing occurrence.
-/
theorem vertexWordSum_eq_of_vertex_sides {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (vertex : Fin (size + 1)) (first last : Canonical)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index))
      (coordinates (values vertex))
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge ≠ vertex)))
    (firstClose : Norm.Basic.normSq (first - coordinates (values vertex)) < prepared.val)
    (lastClose : Norm.Basic.normSq (last - coordinates (values vertex)) < prepared.val)
    (incoming : Triangle.SameSide
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex)) first last)
    (outgoing : Triangle.SameSide (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))) first last) :
    ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate last)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate first)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  have compared := cyclicSum_eq_of_vertex_sides (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) vertex first last prepared firstClose lastClose incoming outgoing
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
  exact compared

/-- Different paid corner-query pairs retain the same left and right winding on the original anchored word.

The original word and coordinate bank give the same cyclic edge table.
Both comparisons therefore use its exact labels, closing occurrence and
retained vertex floor, without rebuilding a word or preparing a new floor.
-/
theorem vertexWordSum_cornerQueries_eq {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (vertex : Fin (size + 1))
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index))
      (coordinates (values vertex))
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge ≠ vertex)))
    (first last : Collar.CornerQueries
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))) prepared.val) :
    (((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate last.val.2)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate first.val.2)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) ∧
    (((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate last.val.1)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate first.val.1)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) := by
  have compared := cyclicSum_cornerQueries_eq (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) vertex prepared first last
  constructor
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.1
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.2

/-- One selected bounded occurrence contributes exactly four to its original finite correction spine. -/
private theorem single_correction_sum {count : Nat} (selected : Fin count) :
    (List.ofFn fun index : Fin count => if index = selected then (4 : Int) else 0).sum = 4 := by
  induction count with
  | zero => exact Fin.elim0 selected
  | succ count previous =>
      refine Fin.cases ?_ (fun selected => ?_) selected
      · rewrite [ofFn_succ]
        change 4 + (List.ofFn fun index : Fin count => if index.succ = (0 : Fin (count + 1)) then
          (4 : Int) else 0).sum = 4
        have same := congrArg List.sum (ofFn_congr (fun index : Fin count => show
            (if index.succ = (0 : Fin (count + 1)) then (4 : Int) else 0) = 0 from by
          have different : index.succ ≠ (0 : Fin (count + 1)) := by
            intro equal
            have values := congrArg Fin.val equal
            exact Nat.noConfusion values
          rewrite [ite_eq_right different]
          rfl))
        have zero := zero_correction_sum (List.ofFn fun index : Fin count => index)
        rewrite [map_ofFn] at zero
        rewrite [same.trans zero]
        rfl
      · rewrite [ofFn_succ]
        change (if (0 : Fin (count + 1)) = selected.succ then (4 : Int) else 0) +
          (List.ofFn fun index : Fin count => if index.succ = selected.succ then (4 : Int) else 0).sum = 4
        have different : (0 : Fin (count + 1)) ≠ selected.succ := by
          intro equal
          have values := congrArg Fin.val equal
          exact Nat.noConfusion values
        rewrite [ite_eq_right different, Purelib.Data.Int.Arithmetic.zero_add]
        have same := congrArg List.sum (ofFn_congr (fun index : Fin count => show
            (if index.succ = selected.succ then (4 : Int) else 0) =
              (if index = selected then (4 : Int) else 0) from by
          by_cases equal : index = selected
          · rewrite [equal, ite_eq_left rfl, ite_eq_left rfl]
            rfl
          · have separate : index.succ ≠ selected.succ :=
              fun same => equal (Fin.ext (Nat.succ.inj (congrArg Fin.val same)))
            rewrite [ite_eq_right separate, ite_eq_right equal]
            rfl))
        exact same.trans (previous selected)

/-- A symmetric query move crossing one original cyclic edge from right to left increases complete winding by four.

The selected occurrence has the exact interior-point crossing correction.
Every other original edge supplies its disjoint-query correction. Their
endpoint connectors telescope on the same original cyclic path, and its
bounded correction spine counts the selected occurrence exactly once.
-/
theorem cyclicSum_query_crossing_difference {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (selected : Fin count) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1) (queryFirst queryLast : Canonical)
    (centered : queryFirst + queryLast =
      Boundary.point positive coordinates selected parameter + Boundary.point positive coordinates selected parameter)
    (left : 0 < Triangle.determinant (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected)) queryLast)
    (disjoint : ∀ edge : Fin count, edge ≠ selected → ∀ sourceTime queryTime : Fraction.Rational,
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → (0 ≤ queryTime ∧ queryTime ≤ 1) →
        Boundary.point positive coordinates edge sourceTime ≠ line queryFirst (queryLast - queryFirst) queryTime) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum + 4 := by
  have compared := pathSum_difference_of_edges (PathEndpoints.cyclic_indices positive) coordinates
    queryFirst queryLast (fun index : Fin count => if index = selected then (4 : Int) else 0) (by
      intro edge _member
      by_cases same : edge = selected
      · subst edge
        rewrite [ite_eq_left rfl]
        exact segment_winding_query_crossing_difference _ _ _ _ parameter interior centered left
      · rewrite [ite_eq_right same]
        exact (segment_winding_query_difference _ _ _ _ (disjoint edge same)).trans (by ring1))
  rewrite [map_ofFn, map_ofFn, map_ofFn] at compared
  have counted : (List.ofFn ((fun index : Fin count => if index = selected then (4 : Int) else 0) ∘
      fun index : Fin count => index)).sum = 4 := single_correction_sum selected
  rewrite [counted] at compared
  let firstTotal := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  let lastTotal := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  let connector := (Path.Segment.segment coordinatePolynomial (coordinates ⟨0, positive⟩ - queryFirst)
    (coordinates ⟨0, positive⟩ - queryLast)).doubledWinding
  change lastTotal = firstTotal + connector - connector + 4 at compared
  change lastTotal = firstTotal + 4
  exact compared.trans (by ring1)

/-- A retained selected-point floor supplies every other-edge disjointness proof for a paid crossing query pair.

Both queries lie in the same retained clearance ball and are symmetric
about the selected original edge selected-point. Its positive left reading
fixes the crossing direction. The selected-edge cache supplies all other
edge exclusions internally, with their original independent parameters.
-/
theorem cyclicSum_query_crossing_difference_of_nearby {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (selected : Fin count) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1) (queryFirst queryLast : Canonical)
    (prepared : Boundary.Clearance positive coordinates (Boundary.point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (firstClose :
      Norm.Basic.normSq (queryFirst - Boundary.point positive coordinates selected parameter) < prepared.val)
    (lastClose : Norm.Basic.normSq (queryLast - Boundary.point positive coordinates selected parameter) < prepared.val)
    (centered : queryFirst + queryLast =
      Boundary.point positive coordinates selected parameter + Boundary.point positive coordinates selected parameter)
    (left : 0 < Triangle.determinant (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected)) queryLast) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queryLast)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queryFirst)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum + 4 := by
  apply cyclicSum_query_crossing_difference positive coordinates selected parameter interior
    queryFirst queryLast centered left
  intro edge different sourceTime queryTime sourceUnit queryUnit
  exact prepared.disjoint_chord queryFirst queryLast firstClose lastClose edge (decide_eq_true different)
    sourceTime queryTime sourceUnit queryUnit

/-- The same retained computed crossing queries increase the complete original cyclic winding by four.

The numerical floor and query pair are value arguments with the original
bounded edge and coordinate owner. Their certificates pay the local
crossing comparison; neither constructor nor any separation work is
replayed to obtain the winding identity.
-/
theorem cyclicSum_crossingQueries {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (selected : Fin count) (parameter : Fraction.Rational)
    (prepared : Boundary.Clearance positive coordinates (Boundary.point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (queries : Boundary.CrossingQueries positive coordinates selected parameter prepared) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum + 4 :=
  cyclicSum_query_crossing_difference_of_nearby positive coordinates selected parameter queries.property.1
    queries.val.1 queries.val.2 prepared queries.property.2.2.2.1 queries.property.2.2.2.2
    queries.property.2.1 queries.property.2.2.1

/-- Every original embedded cyclic boundary computes its own isolated crossing with exact winding increase four.

The original embedding constructs the selected-edge clearance and then
one symmetric paid query pair. Their complete winding comparison consumes
those same retained values, without a supplied radius, query pair,
nonzero direction or other-edge crossing certificate.
-/
theorem cyclicSum_computed_crossing {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (selected : Fin count) (parameter : Fraction.Rational) (interior : 0 < parameter ∧ parameter < 1) :
    let prepared := embedded.edgeClearance selected parameter interior
    let queries := embedded.crossingQueries selected parameter interior prepared
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum + 4 := by
  exact cyclicSum_crossingQueries positive coordinates selected parameter
    (embedded.edgeClearance selected parameter interior)
    (embedded.crossingQueries selected parameter interior (embedded.edgeClearance selected parameter interior))

/-- Retained crossing queries change the exact original anchored vertex-word winding by four.

The original structural word reads its same ordered cyclic edge table.
The retained floor and queries use those same original labels and
coordinates, so the cyclic crossing law transports without a new word,
coordinate bank or repeated geometric preparation.
-/
theorem vertexWordSum_crossingQueries {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (selected : Fin (size + 1)) (parameter : Fraction.Rational)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index))
      (Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (queries : Boundary.CrossingQueries (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) selected parameter prepared) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum + 4 := by
  have compared := cyclicSum_crossingQueries (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) selected parameter prepared queries
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
  exact compared

/-- Every embedded original vertex word computes a paid crossing pair with complete anchored winding increase four.

The original word embedding supplies its own selected-point floor and both
queries. The final law consumes these same cached values on the exact
anchored boundary, requiring no caller radius or crossing certificate.
-/
theorem vertexWordSum_computed_crossing {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (selected : Fin (size + 1)) (parameter : Fraction.Rational) (interior : 0 < parameter ∧ parameter < 1) :
    let prepared := embedded.edgeClearance selected parameter interior
    let queries := embedded.crossingQueries selected parameter interior prepared
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate queries.val.2)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate queries.val.1)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum + 4 := by
  exact vertexWordSum_crossingQueries values coordinates selected parameter
    (embedded.edgeClearance selected parameter interior)
    (embedded.crossingQueries selected parameter interior (embedded.edgeClearance selected parameter interior))

/-- The computed common width preserves both side windings along each original cyclic edge.

The same retained nonneighbor allowance pays every original displacement
and edge request. Both query chords miss the whole original boundary, so
the original closed-edge telescope preserves their complete winding sums.
-/
theorem cyclicSum_offset_successor {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance) (selected : Fin count) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
        (directions (Successor.cyclicSuccessor positive selected)).val width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates selected) (directions selected).val width))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) ∧
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
        (-(directions (Successor.cyclicSuccessor positive selected)).val) width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates selected) (-(directions selected).val) width))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) := by
  let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
  have widthPositive : 0 < width := Collar.widthRequest_positive positive coordinates
    (fun index => (directions index).val) allowancePositive (Boundary.directions_forward directions)
  have clear := Boundary.offset_chord_disjoint directions allowance allowancePositive separated widthPositive
    (Collar.widthRequest_le_displacement positive coordinates (fun index => (directions index).val) allowance)
    (Collar.widthRequest_le_edge positive coordinates (fun index => (directions index).val) allowance)
  constructor
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates
      (Collar.point (coordinates selected) (directions selected).val width)
      (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
        (directions (Successor.cyclicSuccessor positive selected)).val width) (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      exact (clear selected edge sourceTime queryTime sourceUnit queryUnit).1)
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates
      (Collar.point (coordinates selected) (-(directions selected).val) width)
      (Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
        (-(directions (Successor.cyclicSuccessor positive selected)).val) width) (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      exact (clear selected edge sourceTime queryTime sourceUnit queryUnit).2)
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared

/-- Every original bounded vertex has the same right offset winding and the same left offset winding.

The original successor is one complete finite cycle. Repeated adjacent
query transport along its retained orbit reaches every original vertex,
using the same direction bank, allowance and computed common width.
-/
theorem cyclicSum_offsets_eq {count : Nat} (positive : 0 < count) (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance) (first last : Fin count) :
    let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates last) (directions last).val width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates first) (directions first).val width))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) ∧
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates last) (-(directions last).val) width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates first) (-(directions first).val) width))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) := by
  let width := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
  let rightSum (index : Fin count) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates index) (directions index).val width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  let leftSum (index : Fin count) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates index) (-(directions index).val) width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  change rightSum last = rightSum first ∧ leftSum last = leftSum first
  have successive (index : Fin count) :
      rightSum (Successor.cyclicSuccessor positive index) = rightSum index ∧
      leftSum (Successor.cyclicSuccessor positive index) = leftSum index :=
    cyclicSum_offset_successor positive coordinates directions allowance allowancePositive separated index
  have follows (steps : Nat) :
      rightSum (Bijection.iterateForward (Successor.bijection positive) steps first) = rightSum first ∧
      leftSum (Bijection.iterateForward (Successor.bijection positive) steps first) = leftSum first := by
    induction steps with
    | zero => exact ⟨rfl, rfl⟩
    | succ steps inductionHypothesis =>
      rewrite [Bijection.iterateForward_succ]
      have next := successive (Bijection.iterateForward (Successor.bijection positive) steps first)
      exact ⟨next.1.trans inductionHypothesis.1, next.2.trans inductionHypothesis.2⟩
  obtain ⟨steps, reached⟩ := (Successor.bijection_isSingleCycle positive).reaches first last
  have compared := follows steps.val
  exact ⟨(congrArg rightSum reached).symm.trans compared.1, (congrArg leftSum reached).symm.trans compared.2⟩

/-- The same common width gives vertex-independent left and right winding on the original anchored word.

The original word's cyclic edge table retains every label and closing
occurrence. The two complete side comparisons transport to that same table
without rebuilding a word or preparing another direction bank or width.
-/
theorem vertexWordSum_offsets_eq {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance) (first last : Fin (size + 1)) :
    let width := Collar.widthRequest (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) (fun index => (directions index).val) allowance
    (((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (values last)) (directions last).val width))
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates (values first)) (directions first).val width))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) ∧
    (((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (values last)) (-(directions last).val) width))
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates (values first)) (-(directions first).val) width))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) := by
  have compared := cyclicSum_offsets_eq (Nat.zero_lt_succ size) (fun index => coordinates (values index))
    directions allowance allowancePositive separated first last
  dsimp only
  constructor
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.1
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.2

end Purelib.Polynomial.Winding.Polygon.Coordinate
