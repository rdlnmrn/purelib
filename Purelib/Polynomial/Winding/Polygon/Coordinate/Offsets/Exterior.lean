module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Offsets
import Purelib.Polynomial.Winding.Polygon.Coordinate.HalfPlane
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Tactic.Ring

/-! # The exterior side of retained finite boundary offsets -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Data renaming Vector → Vec
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Data.Rat.List.Maximum (exists_maximizer_ofFn)

/-- One side of the original boundary has zero winding at every retained positive paid offset width.

A rightmost original vertex has one query strictly outside the real
coordinate range of the complete boundary. Its winding is zero. The same
retained common-width and radial comparisons transport that zero to every
original vertex without selecting new directions or shrinking the width.
-/
theorem cyclicSum_offsets_one_zero {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (vertex : Fin count) :
    let total (query : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    total (Collar.point (coordinates vertex) (directions vertex).val width) = 0 ∨
      total (Collar.point (coordinates vertex) (-(directions vertex).val) width) = 0 := by
  let total (query : Canonical) : Int := (List.ofFn fun edge : Fin count =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
  change total _ = 0 ∨ total _ = 0
  obtain ⟨selected, maximal⟩ := exists_maximizer_ofFn positive (fun index => (coordinates index).re)
  let requested := Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance
  have requestedPositive : 0 < requested := Collar.widthRequest_positive positive coordinates
    (fun index => (directions index).val) allowancePositive (Boundary.directions_forward directions)
  have radial (index : Fin count) := cyclicSum_offset_widths_eq positive coordinates directions
    allowance allowancePositive separated requestedPositive widthPositive (Basic.le_refl _) paid index
  have common := cyclicSum_offsets_eq positive coordinates directions allowance allowancePositive
    separated selected vertex
  have compared :
      total (Collar.point (coordinates vertex) (directions vertex).val width) =
        total (Collar.point (coordinates selected) (directions selected).val width) ∧
      total (Collar.point (coordinates vertex) (-(directions vertex).val) width) =
        total (Collar.point (coordinates selected) (-(directions selected).val) width) :=
    ⟨(radial vertex).1.trans (common.1.trans (radial selected).1.symm),
      (radial vertex).2.trans (common.2.trans (radial selected).2.symm)⟩
  rcases Boundary.rightmost_offset_exterior directions selected maximal widthPositive with rightOutside | leftOutside
  · exact .inl (compared.1.trans (cyclicSum_eq_zero_of_real_lt positive coordinates _ rightOutside))
  · exact .inr (compared.2.trans (cyclicSum_eq_zero_of_real_lt positive coordinates _ leftOutside))

/-- The two side windings of an embedded boundary are either zero and four or minus four and zero.

An exterior side supplies zero, and the same retained embedding supplies
the four-unit left-minus-right crossing law. The alternative records the
boundary's orientation; no orientation certificate is supplied or inferred
from a finite attempt.
-/
theorem cyclicSum_offset_side_pairs {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Boundary.Embedded positive coordinates)
    (directions : (vertex : Fin count) →
      Segment.ForwardDirection (coordinates (Predecessor.cyclicPredecessor positive vertex))
        (coordinates vertex) (coordinates (Successor.cyclicSuccessor positive vertex)))
    (allowance : Fraction.Rational) (allowancePositive : 0 < allowance)
    (separated : Boundary.NonneighborBound positive coordinates allowance)
    {width : Fraction.Rational} (widthPositive : 0 < width)
    (paid : width ≤ Collar.widthRequest positive coordinates (fun index => (directions index).val) allowance)
    (vertex : Fin count) :
    let total (query : Canonical) : Int := (List.ofFn fun edge : Fin count =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge) (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum
    let right := total (Collar.point (coordinates vertex) (directions vertex).val width)
    let left := total (Collar.point (coordinates vertex) (-(directions vertex).val) width)
    (right = 0 ∧ left = 4) ∨ (right = -4 ∧ left = 0) := by
  have jump := cyclicSum_offset_sides_difference positive coordinates embedded directions
    allowance allowancePositive separated widthPositive paid vertex
  have zero := cyclicSum_offsets_one_zero positive coordinates directions allowance allowancePositive
    separated widthPositive paid vertex
  dsimp only at zero ⊢
  rcases zero with rightZero | leftZero
  · exact .inl ⟨rightZero, jump.trans ((congrArg (fun value : Int => value + 4) rightZero).trans (by decide))⟩
  · refine .inr ⟨?_, leftZero⟩
    calc
      _ = (_ + 4) - 4 := by ring1
      _ = _ := congrArg (fun value : Int => value - 4) jump.symm
      _ = (0 : Int) - 4 := congrArg (fun value : Int => value - 4) leftZero
      _ = -4 := by decide

/-- The same original anchored word retains exactly one of the two oriented side-winding pairs.

The original boundary table preserves both endpoint readings and all
ordered closing occurrences. Its embedding and query preparation remain
those of the supplied word and coordinate bank.
-/
theorem vertexWordSum_offset_side_pairs {vertexCount size : Nat}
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
    let total (query : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
    let right := total (Collar.point (coordinates (values vertex)) (directions vertex).val width)
    let left := total (Collar.point (coordinates (values vertex)) (-(directions vertex).val) width)
    (right = 0 ∧ left = 4) ∨ (right = -4 ∧ left = 0) := by
  have compared := cyclicSum_offset_side_pairs (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) embedded directions allowance allowancePositive
    separated widthPositive paid vertex
  let total (query : Canonical) : Int := ((VertexWord.boundary values).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate query)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum
  let cyclic (query : Canonical) : Int := (List.ofFn fun edge : Fin (size + 1) =>
    (Path.Segment.segment (Translated.translatedCoordinate query) (coordinates (values edge))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) edge)))).doubledWinding).sum
  have reading (query : Canonical) : total query = cyclic query := by
    unfold total cyclic
    rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn]
    rfl
  change (total _ = 0 ∧ total _ = 4) ∨ (total _ = -4 ∧ total _ = 0)
  rcases compared with positive | negative
  · exact .inl ⟨(reading _).trans positive.1, (reading _).trans positive.2⟩
  · exact .inr ⟨(reading _).trans negative.1, (reading _).trans negative.2⟩

end Purelib.Polynomial.Winding.Polygon.Coordinate
