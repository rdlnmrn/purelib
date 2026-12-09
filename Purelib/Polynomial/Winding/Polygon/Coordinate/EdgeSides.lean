module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-! # Winding comparisons on a retained edge side -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

/-- Paid queries on the same side of a selected edge have identical cyclic winding.

The retained selected-point clearance excludes every other original edge
from their whole query chord. Their common strict side reading excludes
the selected supporting line, so the original closed path has no winding
change. The original parameter and numerical clearance remain unchanged.
-/
theorem cyclicSum_eq_of_edge_sides {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) (selected : Fin count) (parameter : Fraction.Rational)
    (first last : Canonical)
    (prepared : Boundary.Clearance positive coordinates
      (Boundary.point positive coordinates selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (firstClose :
      Norm.Basic.normSq (first - Boundary.point positive coordinates selected parameter) <
        prepared.val)
    (lastClose :
      Norm.Basic.normSq (last - Boundary.point positive coordinates selected parameter) <
        prepared.val)
    (side : Triangle.SameSide (coordinates selected)
      (coordinates (Successor.cyclicSuccessor positive selected)) first last) :
    (List.ofFn fun edge : Fin count => (Path.Segment.segment (Translated.translatedCoordinate last)
      (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum =
      (List.ofFn fun edge : Fin count =>
        (Path.Segment.segment (Translated.translatedCoordinate first) (coordinates edge)
          (coordinates (Successor.cyclicSuccessor positive edge))).doubledWinding).sum := by
  have compared := pathSum_eq_of_query_segment (PathEndpoints.cyclic_indices positive)
    coordinates first last (by
      intro edge _member sourceTime queryTime sourceUnit queryUnit
      by_cases same : edge = selected
      · subst edge
        exact side.disjoint sourceTime queryTime queryUnit
      · exact prepared.disjoint_chord first last firstClose lastClose edge (decide_eq_true same)
          sourceTime queryTime sourceUnit queryUnit)
  rewrite [map_ofFn, map_ofFn] at compared
  exact compared

/-- Paid same-side queries retain the complete winding of the original anchored vertex word.

The selected point, retained clearance and strict side readings use the
same original bounded occurrences. The cyclic comparison transports
through the exact ordered boundary table, preserving every label and
closing occurrence without computing another word or clearance.
-/
theorem vertexWordSum_eq_of_edge_sides {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (selected : Fin (size + 1)) (parameter : Fraction.Rational) (first last : Canonical)
    (prepared : Boundary.Clearance (Nat.zero_lt_succ size) (fun index => coordinates (values index))
      (Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (values index)) selected parameter)
      (fun edge => decide (edge ≠ selected)))
    (firstClose : Norm.Basic.normSq (first - Boundary.point (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) selected parameter) < prepared.val)
    (lastClose : Norm.Basic.normSq (last - Boundary.point (Nat.zero_lt_succ size)
      (fun index => coordinates (values index)) selected parameter) < prepared.val)
    (side : Triangle.SameSide (coordinates (values selected))
      (coordinates (values (Successor.cyclicSuccessor (Nat.zero_lt_succ size) selected)))
        first last) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate last)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate first)
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  have compared := cyclicSum_eq_of_edge_sides (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) selected parameter first last prepared
    firstClose lastClose side
  rewrite [VertexWord.boundary_eq_ofFn (Nat.zero_lt_succ size) values, map_ofFn, map_ofFn]
  exact compared

end Purelib.Polynomial.Winding.Polygon.Coordinate
