module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets.Local
import Purelib.Polynomial.Winding.Polygon.Erase
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Segment.Neighborhood
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-!
# Winding along positive portions of one original affine fibre

A closed original word has constant winding on a positive unit fibre
which avoids all of its original edges. Local negative edge or corner
readings identify that constant with the same retained right-side value.
-/

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- Two positive unit coefficients on an edge-avoiding original affine fibre have the same anchored winding.

The chord between the two queries stays at positive unit coefficients of
that same fibre. The original closed edge list therefore pays the query
homotopy without including its possibly boundary-valued zero endpoint.
-/
public theorem vertexWordSum_eq_of_positive_fibre {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (origin target : Canonical)
    (off : ∀ ratio : Fraction.Rational, (0 < ratio ∧ ratio ≤ 1) →
      ∀ (edge : Fin (size + 1)) (edgeTime : Fraction.Rational), (0 ≤ edgeTime ∧ edgeTime ≤ 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line origin (target - origin) ratio)
    (first last : Fraction.Rational) (firstUnit : 0 < first ∧ first ≤ 1)
    (lastUnit : 0 < last ∧ last ≤ 1) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate (line origin (target - origin) last))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (line origin (target - origin) first))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  let positive := Nat.zero_lt_succ size
  let wordCoordinates := fun index : Fin (size + 1) => coordinates (values index)
  let firstQuery := line origin (target - origin) first
  let lastQuery := line origin (target - origin) last
  have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive) wordCoordinates
    firstQuery lastQuery (by
      intro edge _member edgeTime queryTime edgeUnit queryUnit
      have between := Box.coordinate_between
        ⟨Basic.min_le_left first last, Basic.le_max_left first last⟩
        ⟨Basic.min_le_right first last, Basic.le_max_right first last⟩ queryUnit
      have ratioPositive : 0 < first + queryTime * (last - first) :=
        (Basic.lt_min firstUnit.1 lastUnit.1).trans_le between.1
      have ratioLe : first + queryTime * (last - first) ≤ 1 :=
        between.2.trans (Basic.max_le firstUnit.2 lastUnit.2)
      have avoided := off (first + queryTime * (last - first)) ⟨ratioPositive, ratioLe⟩ edge edgeTime edgeUnit
      have chord := line_between origin target first last queryTime
      intro meeting
      exact avoided (meeting.trans chord))
  rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at compared
  have firstRead := Basic.edgeSum_eq_cyclicSum (Translated.translatedCoordinate firstQuery)
    coordinates positive values
  have lastRead := Basic.edgeSum_eq_cyclicSum (Translated.translatedCoordinate lastQuery)
    coordinates positive values
  exact lastRead.trans (compared.trans firstRead.symm)

/-- A negative side beyond an original interior edge fixes zero winding throughout its avoiding positive fibre.

One original edge clearance gives a small positive query in the same
negative side. Local side comparison reads the supplied original
common-width right value, then positive-fibre homotopy preserves it.
-/
public theorem vertexWordSum_zero_of_negative_edge_fibre {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size) (fun index => coordinates (values index)))
    (directions : (vertex : Fin (size + 1)) →
      Segment.ForwardDirection (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
        (coordinates (values vertex))
        (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance)
    (selected : Fin (size + 1)) (parameter : Fraction.Rational)
    (interior : 0 < parameter ∧ parameter < 1) (target : Canonical)
    (negative : Triangle.determinant (coordinates (values selected))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) selected))) target < 0)
    (rightZero :
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate
          (Collar.point (coordinates (values selected)) (directions selected).val
            (Collar.widthRequest (Nat.zero_lt_succ size) (fun index => coordinates (values index))
              (fun index => (directions index).val) allowance)))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0)
    (off : ∀ ratio : Fraction.Rational, (0 < ratio ∧ ratio ≤ 1) →
      ∀ (edge : Fin (size + 1)) (edgeTime : Fraction.Rational), (0 ≤ edgeTime ∧ edgeTime ≤ 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) selected parameter)
            (target - Boundary.point (Nat.zero_lt_succ size)
              (fun index => coordinates (values index)) selected parameter) ratio)
    (ratio : Fraction.Rational) (ratioUnit : 0 < ratio ∧ ratio ≤ 1) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) selected parameter)
          (target - Boundary.point (Nat.zero_lt_succ size)
            (fun index => coordinates (values index)) selected parameter) ratio))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  let positive := Nat.zero_lt_succ size
  let wordCoordinates := fun index : Fin (size + 1) => coordinates (values index)
  let center := Boundary.point positive wordCoordinates selected parameter
  let first := wordCoordinates selected
  let last := wordCoordinates (Successor.cyclicSuccessor positive selected)
  let prepared := embedded.edgeClearance selected parameter interior
  obtain ⟨small, smallUnit, close⟩ := Segment.exists_positive_point_near_source center target prepared.property.1
  let query := line center (target - center) small
  have firstZero : Triangle.determinant first last first = 0 := by unfold Triangle.determinant; ring1
  have lastZero : Triangle.determinant first last last = 0 := by unfold Triangle.determinant; ring1
  have centerZero : Triangle.determinant first last center = 0 :=
    (Triangle.determinant_line first last first last parameter).trans
      (by rewrite [firstZero, lastZero]; ring1)
  have reading : Triangle.determinant first last query = small * Triangle.determinant first last target :=
    (Triangle.determinant_line first last center target small).trans (by rewrite [centerZero]; ring1)
  have queryNegative : Triangle.determinant first last query < 0 := reading.trans_lt
    (Arithmetic.mul_neg_of_pos_of_neg_direct smallUnit.1 negative)
  have localReading := (cyclicSum_eq_offset_sides_of_nearby positive wordCoordinates directions allowance
    allowancePositive separated selected parameter ⟨interior.1.le, interior.2.le⟩ prepared query close).1 queryNegative
  have queryRead := Basic.edgeSum_eq_cyclicSum (Translated.translatedCoordinate query) coordinates positive values
  have rightRead := Basic.edgeSum_eq_cyclicSum (Translated.translatedCoordinate
    (Collar.point first (directions selected).val
      (Collar.widthRequest positive wordCoordinates (fun index => (directions index).val) allowance)))
    coordinates positive values
  have queryZero := queryRead.trans (localReading.trans (rightRead.symm.trans rightZero))
  exact (vertexWordSum_eq_of_positive_fibre values coordinates center target off small ratio smallUnit ratioUnit).trans
    queryZero

/-- A negative incident sector fixes the zero winding on every avoiding positive fibre from that vertex.

The supplied reference is an actual original right-side query inside the
same retained nonincident clearance. Both incident readings are negative
at the reference and target. A small positive fibre query has those same
strict signs, so original vertex-side homotopy identifies its winding.
-/
public theorem vertexWordSum_zero_of_negative_vertex_fibre {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (vertex : Fin (size + 1)) (target reference : Canonical)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index))
      (coordinates (values vertex))
      (fun edge => decide (edge ≠ vertex ∧ Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge ≠ vertex)))
    (referenceClose : Norm.Basic.normSq (reference - coordinates (values vertex)) < prepared.val)
    (incomingReference : Triangle.determinant
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex)) reference < 0)
    (outgoingReference : Triangle.determinant (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))) reference < 0)
    (incomingTarget : Triangle.determinant
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex)) target < 0)
    (outgoingTarget : Triangle.determinant (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))) target < 0)
    (referenceZero : ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0)
    (off : ∀ ratio : Fraction.Rational, (0 < ratio ∧ ratio ≤ 1) →
      ∀ (edge : Fin (size + 1)) (edgeTime : Fraction.Rational), (0 ≤ edgeTime ∧ edgeTime ≤ 1) →
        Boundary.point (Nat.zero_lt_succ size) (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values vertex)) (target - coordinates (values vertex)) ratio)
    (ratio : Fraction.Rational) (ratioUnit : 0 < ratio ∧ ratio ≤ 1) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate
        (line (coordinates (values vertex)) (target - coordinates (values vertex)) ratio))
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  let origin := coordinates (values vertex)
  let previous := coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex))
  let next := coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))
  obtain ⟨small, smallUnit, close⟩ := Segment.exists_positive_point_near_source origin target prepared.property.1
  let query := line origin (target - origin) small
  have incomingZero : Triangle.determinant previous origin origin = 0 := by unfold Triangle.determinant; ring1
  have outgoingZero : Triangle.determinant origin next origin = 0 := by unfold Triangle.determinant; ring1
  have incomingReading : Triangle.determinant previous origin query =
      small * Triangle.determinant previous origin target :=
    (Triangle.determinant_line previous origin origin target small).trans (by rewrite [incomingZero]; ring1)
  have outgoingReading : Triangle.determinant origin next query = small * Triangle.determinant origin next target :=
    (Triangle.determinant_line origin next origin target small).trans (by rewrite [outgoingZero]; ring1)
  have incomingNegative := incomingReading.trans_lt
    (Arithmetic.mul_neg_of_pos_of_neg_direct smallUnit.1 incomingTarget)
  have outgoingNegative := outgoingReading.trans_lt
    (Arithmetic.mul_neg_of_pos_of_neg_direct smallUnit.1 outgoingTarget)
  have localReading := vertexWordSum_eq_of_vertex_sides values coordinates vertex reference query prepared
    referenceClose close (.inr ⟨incomingReference, incomingNegative⟩) (.inr ⟨outgoingReference, outgoingNegative⟩)
  have queryZero := localReading.trans referenceZero
  exact (vertexWordSum_eq_of_positive_fibre values coordinates origin target off small ratio smallUnit ratioUnit).trans
    queryZero

end Purelib.Polynomial.Winding.Polygon.Coordinate
