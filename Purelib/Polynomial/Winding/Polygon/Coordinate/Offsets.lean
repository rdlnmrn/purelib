module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Winding comparisons within retained boundary offsets -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- Two positive widths paid by the same common request have identical winding on each side of an original vertex.

The direction bank and nonneighbor floor remain fixed. The complete radial
query chords avoid every original boundary edge, so closed-path endpoint
corrections cancel independently on the right and on the left.
-/
theorem cyclicSum_offset_widths_eq {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    {firstWidth lastWidth : Fraction.Rational} (firstPositive : 0 < firstWidth) (lastPositive : 0 < lastWidth)
    (firstPaid : firstWidth ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (lastPaid : lastWidth ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (vertex : Fin count) :
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates vertex) (directions vertex).val lastWidth))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates vertex) (directions vertex).val firstWidth))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) ∧
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates vertex) (-(directions vertex).val) lastWidth))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates vertex) (-(directions vertex).val) firstWidth))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) := by
  have clear := Boundary.offset_width_chord_disjoint directions allowance allowancePositive separated
    firstPositive lastPositive firstPaid lastPaid vertex
  constructor
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates
      (Collar.point (coordinates vertex) (directions vertex).val firstWidth)
      (Collar.point (coordinates vertex) (directions vertex).val lastWidth) (by
        intro edge _member sourceTime queryTime sourceUnit queryUnit
        exact (clear edge sourceTime queryTime sourceUnit queryUnit).1)
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates
      (Collar.point (coordinates vertex) (-(directions vertex).val) firstWidth)
      (Collar.point (coordinates vertex) (-(directions vertex).val) lastWidth) (by
        intro edge _member sourceTime queryTime sourceUnit queryUnit
        exact (clear edge sourceTime queryTime sourceUnit queryUnit).2)
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared

/-- Both side windings on the same anchored vertex word are independent of the positive paid width.

The retained original word supplies its identical ordered cyclic edge
table. Only the two scalar widths differ; its coordinates, labels,
direction witnesses and nonneighbor allowance remain unchanged.
-/
theorem vertexWordSum_offset_widths_eq {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance)
    {firstWidth lastWidth : Fraction.Rational} (firstPositive : 0 < firstWidth) (lastPositive : 0 < lastWidth)
    (firstPaid : firstWidth ≤ Collar.widthRequest (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) (fun index => (directions index).val) allowance)
    (lastPaid : lastWidth ≤ Collar.widthRequest (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) (fun index => (directions index).val) allowance)
    (vertex : Fin (size + 1)) :
    (((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (values vertex)) (directions vertex).val lastWidth))
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates (values vertex)) (directions vertex).val firstWidth))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) ∧
    (((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (values vertex)) (-(directions vertex).val) lastWidth))
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates (values vertex)) (-(directions vertex).val) firstWidth))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum) := by
  have compared := cyclicSum_offset_widths_eq (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) directions allowance allowancePositive separated
    firstPositive lastPositive firstPaid lastPaid vertex
  constructor
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.1
  · rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
    exact compared.2

/-- Every bounded point on either paid offset chord has its original starting vertex's side winding.

The complete prefix from the retained starting query to the selected
point avoids every closed original boundary edge. Its endpoint connector
sum therefore vanishes on the same original cyclic path.
-/
theorem cyclicSum_offset_edge_eq {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (selected : Fin count) (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1) :
    let rightStart := Collar.point (coordinates selected) (directions selected).val width
    let rightFinish := Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
      (directions (Successor.cyclicSuccessor positive selected)).val width
    let leftStart := Collar.point (coordinates selected) (-(directions selected).val) width
    let leftFinish := Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
      (-(directions (Successor.cyclicSuccessor positive selected)).val) width
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (line rightStart (rightFinish - rightStart) parameter))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate rightStart)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) ∧
    ((List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (line leftStart (leftFinish - leftStart) parameter))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate leftStart)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum) := by
  let rightStart := Collar.point (coordinates selected) (directions selected).val width
  let rightFinish := Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
    (directions (Successor.cyclicSuccessor positive selected)).val width
  let leftStart := Collar.point (coordinates selected) (-(directions selected).val) width
  let leftFinish := Collar.point (coordinates (Successor.cyclicSuccessor positive selected))
    (-(directions (Successor.cyclicSuccessor positive selected)).val) width
  have clear (edge : Fin count) (sourceTime queryTime : Fraction.Rational)
      (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (queryUnit : 0 ≤ queryTime ∧ queryTime ≤ 1) :=
    Boundary.offset_subsegment_disjoint directions allowance allowancePositive separated widthPositive paid
      selected edge 0 parameter sourceTime queryTime ⟨Basic.le_refl _, by decide⟩ parameterUnit sourceUnit queryUnit
  constructor
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates rightStart
      (line rightStart (rightFinish - rightStart) parameter) (by
        intro edge _member sourceTime queryTime sourceUnit queryUnit
        exact (by simpa only [Boundary.point, line_zero, rightStart, rightFinish] using
          (clear edge sourceTime queryTime sourceUnit queryUnit).1))
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared
  · have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) coordinates leftStart
      (line leftStart (leftFinish - leftStart) parameter) (by
        intro edge _member sourceTime queryTime sourceUnit queryUnit
        exact (by simpa only [Boundary.point, line_zero, leftStart, leftFinish] using
          (clear edge sourceTime queryTime sourceUnit queryUnit).2))
    rewrite [map_ofFn, map_ofFn] at compared
    exact compared

/-- The left side winding exceeds the right side winding by four for every positive paid offset.

At the middle of the selected original edge, the opposite offset queries
are symmetric and have a positive left reading. Their joining chord meets
no other original edge. The isolated crossing identity therefore gives
four, and the two original offset chords transport that difference back
to the retained vertex queries without changing the width or directions.
-/
theorem cyclicSum_offset_sides_difference {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (vertex : Fin count) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates vertex) (-(directions vertex).val) width))
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates vertex) (directions vertex).val width))
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum + 4 := by
  let parameter : Fraction.Rational := 1 / 2
  have interior : 0 < parameter ∧ parameter < 1 := by decide
  have parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1 := ⟨interior.1.1, interior.2.1⟩
  let next := Successor.cyclicSuccessor positive vertex
  let first := coordinates vertex
  let last := coordinates next
  let firstDirection := (directions vertex).val
  let lastDirection := (directions next).val
  let normal := line firstDirection (lastDirection - firstDirection) parameter
  let center := Boundary.point positive coordinates vertex parameter
  let right := Collar.point center normal width
  let left := Collar.point center (-normal) width
  let total (query : Canonical) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  have forward := Boundary.directions_forward directions vertex
  have projected := Box.coordinate_between
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ parameterUnit
      (first := Collar.projection first last firstDirection)
      (last := Collar.projection first last lastDirection)
  have normalPositive : 0 < Collar.projection first last normal := by
    rewrite [Collar.projection_direction_line]
    have floorPositive := Basic.lt_min forward.1 forward.2
    exact ⟨Basic.le_trans _ _ _ floorPositive.1 projected.1,
      fun reverse => floorPositive.2 (Basic.le_trans _ _ _ projected.1 reverse)⟩
  have leftPositive : 0 < Triangle.determinant first last left := by
    change 0 < Triangle.determinant first last
      (Collar.point (line first (last - first) parameter) (-normal) width)
    rewrite [(Collar.point_line_determinants first last normal width parameter).2]
    exact Arithmetic.mul_pos_direct widthPositive normalPositive
  have jumped : total left = total right + 4 :=
    cyclicSum_query_crossing_difference positive coordinates vertex parameter interior right left
      (Collar.point_pair_centered center normal width) leftPositive (by
        intro edge different sourceTime queryTime sourceUnit queryUnit
        exact Boundary.offset_crossing_disjoint embedded directions allowance allowancePositive separated
          widthPositive paid vertex edge different parameter interior sourceTime queryTime sourceUnit queryUnit)
  have along := cyclicSum_offset_edge_eq positive coordinates directions allowance allowancePositive separated
    widthPositive paid vertex parameter parameterUnit
  have rightRead := Collar.point_line first last firstDirection lastDirection width parameter
  have leftRead := Collar.point_line_neg first last firstDirection lastDirection width parameter
  have rightSame : total right = total (Collar.point first firstDirection width) :=
    (congrArg total rightRead).symm.trans along.1
  have leftSame : total left = total (Collar.point first (-firstDirection) width) :=
    (congrArg total leftRead).symm.trans along.2
  exact leftSame.symm.trans (jumped.trans (congrArg (fun value : Int => value + 4) rightSame))

/-- The original anchored vertex word has the same left-minus-right winding difference four.

Its embedding, finite nonneighbor floor and positive paid width refer to
the same retained labels and coordinate bank. The cyclic side comparison
transports through the original ordered boundary table, without a new word
or additional geometric preparation.
-/
theorem vertexWordSum_offset_sides_difference {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) (fun index => (directions index).val) allowance)
    (vertex : Fin (size + 1)) :
    ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
      (Collar.point (coordinates (values vertex)) (-(directions vertex).val) width))
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge => (Path.Segment.segment (Translated.translatedCoordinate
        (Collar.point (coordinates (values vertex)) (directions vertex).val width))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum + 4 := by
  have compared := cyclicSum_offset_sides_difference (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) embedded directions allowance allowancePositive separated
    widthPositive paid vertex
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
  exact compared

end Purelib.Polynomial.Winding.Polygon.Coordinate
