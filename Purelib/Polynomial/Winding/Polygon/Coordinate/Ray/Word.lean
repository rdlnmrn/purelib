module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-! # Ray winding classification on original anchored vertex words -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Data renaming Vector → Vec
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- Winding four on the original anchored word fixes its right and left side windings
to zero and four.

The known query, embedding, directions and allowance retain the same
original labels and coordinate bank. Scalar transport through that word's
exact cyclic table applies finite ray classification without another
boundary, orientation certificate or query preparation.
-/
theorem vertexWordSum_positive_side_pair {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)))
    (directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance)
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (values index)) edge time ≠ reference)
    (known : ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (anchor : Fin (size + 1)) :
    let width := Collar.widthRequest (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) (fun index => (directions index).val) allowance
    let total (query : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
    total (Collar.point (coordinates (values anchor)) (directions anchor).val width) = 0 ∧
      total (Collar.point (coordinates (values anchor)) (-(directions anchor).val) width) = 4 := by
  let total (query : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let cyclic (query : Canonical) : Int := (List.ofFn fun edge : Fin (size + 1) =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates (values edge))
      (coordinates
        (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge)))).doubledWinding).sum
  have reading (query : Canonical) : total query = cyclic query := by
    unfold total cyclic
    rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn]
    rfl
  have knownCyclic : cyclic reference = 4 := (reading reference).symm.trans known
  have compared := cyclicSum_positive_side_pair (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) embedded directions allowance allowancePositive
    separated reference referenceOff knownCyclic anchor
  change total _ = 0 ∧ total _ = 4
  exact ⟨(reading _).trans compared.1, (reading _).trans compared.2⟩

/-- The original positively oriented anchored word has winding zero or four at every
off-boundary query.

The reference query's winding-four reading fixes orientation on the same
retained boundary. Its original ordered cyclic table transports the finite
ray classification back to the anchored word, preserving all endpoint
labels and its closing occurrence without a Jordan or filling certificate.
-/
theorem vertexWordSum_query_eq_zero_or_four {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)))
    (directions : (vertex : Fin (size + 1)) → Segment.ForwardDirection
      (coordinates (values (Predecessor.cyclicPredecessor (Nat.zero_lt_succ size) vertex)))
      (coordinates (values vertex))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) vertex))))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) allowance)
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (values index)) edge time ≠ reference)
    (known : ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (query : Canonical)
    (off : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (values index)) edge time ≠ query) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 ∨
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate query)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4 := by
  let total (point : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let cyclic (point : Canonical) : Int := (List.ofFn fun edge : Fin (size + 1) =>
    (Path.Segment.segment (Translated.translatedCoordinate point)
      (coordinates (values edge))
      (coordinates
        (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge)))).doubledWinding).sum
  have reading (point : Canonical) : total point = cyclic point := by
    unfold total cyclic
    rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn]
    rfl
  have knownCyclic : cyclic reference = 4 := (reading reference).symm.trans known
  have compared := cyclicSum_query_eq_zero_or_four (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) embedded directions allowance allowancePositive
    separated reference referenceOff knownCyclic query off
  change total query = 0 ∨ total query = 4
  rcases compared with zero | four
  · exact .inl ((reading query).trans zero)
  · exact .inr ((reading query).trans four)

end Purelib.Polynomial.Winding.Polygon.Coordinate
