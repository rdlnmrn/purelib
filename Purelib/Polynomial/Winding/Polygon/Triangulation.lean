module
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Winding.Polygon.Triangle
import Purelib.Data.Int.Order

public import Purelib.Polynomial.Winding.Polygon.Basic
public import Purelib.Topology.Polygon.Stokes
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-!
# Polynomial winding on retained finite triangulations

Every original face contributes its three directed segment indices.
The retained incidence certificate reorders those same occurrences into
the boundary and opposite internal pairs, which cancel exactly. No
geometric nonoverlap, nonvanishing or orientation assumption is needed.
-/

public section

namespace Purelib.Polynomial.Winding.Polygon.Basic

open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Geometry.Rational.Affine
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes

variable {vertexCount faceCount : Nat}

/-- Reordering the same directed occurrences preserves their integer polynomial winding sum. -/
theorem winding_reordering (polynomial : CoefficientPolynomial)
    (coordinates : Fin vertexCount → Canonical) {first last : List (OrientedEdge vertexCount)}
    (ordering : EdgeReordering first last) :
    (first.map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum =
      (last.map fun edge =>
        (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  induction ordering with
  | nil => rfl
  | cons edge _ previous => exact congrArg (fun reading : Int => _ + reading) previous
  | swap first last remaining =>
      change _ + (_ + _) = _ + (_ + _)
      exact (Arithmetic.add_assoc _ _ _).symm.trans
        ((congrArg (fun reading : Int => reading + _) (Arithmetic.add_comm _ _)).trans
          (Arithmetic.add_assoc _ _ _))
  | trans _ _ first last => exact first.trans last

/-- The indexed triangle winding sum reads its exact flattened original boundary occurrences. -/
private theorem triangleSum_eq_occurrenceSum (polynomial : CoefficientPolynomial)
    (coordinates : Fin vertexCount → Canonical) (faces : Fin faceCount → OrientedTriangle vertexCount) :
    (List.ofFn fun index : Fin faceCount =>
      (Path.Segment.segment polynomial (coordinates (faces index).first)
        (coordinates (faces index).second)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (faces index).second)
        (coordinates (faces index).third)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (faces index).third)
        (coordinates (faces index).first)).doubledWinding).sum =
      ((triangleEdgeOccurrences faces).map fun edge =>
        (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  induction faceCount with
  | zero => rfl
  | succ faceCount previous =>
      have edges : triangleEdgeOccurrences faces =
          (faces 0).boundary ++ triangleEdgeOccurrences (fun index : Fin faceCount => faces index.succ) := by
        unfold triangleEdgeOccurrences
        rewrite [OfFn.Basic.ofFn_succ]
        rfl
      rewrite [OfFn.Basic.ofFn_succ, edges, Map.map_append,
        Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc]
      let first := (Path.Segment.segment polynomial (coordinates (faces 0).first)
        (coordinates (faces 0).second)).doubledWinding
      let middle := (Path.Segment.segment polynomial (coordinates (faces 0).second)
        (coordinates (faces 0).third)).doubledWinding
      let last := (Path.Segment.segment polynomial (coordinates (faces 0).third)
        (coordinates (faces 0).first)).doubledWinding
      have added := congrArg (fun reading : Int => (first + middle + last) + reading)
        (previous (fun index : Fin faceCount => faces index.succ))
      exact added.trans (by
        change (first + middle + last) + _ = (first + (middle + (last + 0))) + _
        ring1)

/-- Every retained opposite internal pair has zero total polynomial segment winding. -/
private theorem paired_winding_zero (polynomial : CoefficientPolynomial)
    (coordinates : Fin vertexCount → Canonical) (edges : List (OrientedEdge vertexCount)) :
    ((pairedEdgeOccurrences edges).map fun edge =>
      (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  induction edges with
  | nil => rfl
  | cons edge remaining previous =>
      let forward := (Path.Segment.segment polynomial (coordinates edge.start)
        (coordinates edge.finish)).doubledWinding
      let backward := (Path.Segment.segment polynomial (coordinates edge.finish)
        (coordinates edge.start)).doubledWinding
      have added := congrArg (fun reading : Int => forward + (backward + reading)) previous
      calc
        _ = forward + (backward + 0) := added
        _ = 0 := by
          have reverse : backward = -forward := segmentRaw_reverse polynomial
            (coordinates edge.start) (coordinates edge.finish)
          rewrite [reverse]
          ring1

/-- All original face windings sum to the boundary winding of the same retained finite triangulation.

The incidence certificate preserves directed occurrences and their
multiplicities. Each displayed internal edge cancels only with its own
reverse, even when coordinates coincide or the polynomial vanishes on a
face or edge. This accounting identity makes no geometric filling claim.
-/
theorem triangleSum_eq_boundarySum (polynomial : CoefficientPolynomial)
    (coordinates : Fin vertexCount → Canonical) (mesh : Triangulation vertexCount faceCount) :
    (List.ofFn fun index : Fin faceCount =>
      (Path.Segment.segment polynomial (coordinates (mesh.faces index).first)
        (coordinates (mesh.faces index).second)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (mesh.faces index).second)
        (coordinates (mesh.faces index).third)).doubledWinding +
      (Path.Segment.segment polynomial (coordinates (mesh.faces index).third)
        (coordinates (mesh.faces index).first)).doubledWinding).sum =
      (mesh.boundary.map fun edge =>
        (Path.Segment.segment polynomial (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum := by
  have ordering := winding_reordering polynomial coordinates mesh.incidence
  rewrite [Map.map_append, Fold.sum_append Arithmetic.zero_add Arithmetic.add_assoc,
    paired_winding_zero] at ordering
  exact (triangleSum_eq_occurrenceSum polynomial coordinates mesh.faces).trans
    (ordering.trans (by ring1))

/-- Positive original faces have nonnegative total winding about every queried point on their same indexed table.

Each face retains its own three directed coordinate segments. The exact
positive-triangle bound includes boundary and vertex contacts, so this
finite sum needs no nonvanishing or geometric nonoverlap certificate.
-/
theorem triangleSum_nonnegative (center : Canonical) (coordinates : Fin vertexCount → Canonical)
    (faces : Fin faceCount → OrientedTriangle vertexCount)
    (positive : ∀ index, 0 < Triangle.determinant (coordinates (faces index).first)
      (coordinates (faces index).second) (coordinates (faces index).third)) :
    0 ≤ (List.ofFn fun index : Fin faceCount =>
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).first)
        (coordinates (faces index).second)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).second)
        (coordinates (faces index).third)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).third)
        (coordinates (faces index).first)).doubledWinding).sum := by
  induction faceCount with
  | zero => exact Order.le_refl 0
  | succ faceCount previous =>
      rewrite [OfFn.Basic.ofFn_succ]
      exact Order.add_nonneg
        (Coordinate.triangle_winding_bounds center (coordinates (faces 0).first)
          (coordinates (faces 0).second) (coordinates (faces 0).third) (positive 0)).1
        (previous (fun index : Fin faceCount => faces index.succ) (fun index => positive index.succ))

/-- The same retained positive triangulation has nonnegative boundary winding about every queried point.

Original face positivity supplies the nonnegative sum. The exact retained
incidence certificate cancels the same opposite internal occurrences and
reads that sum on the original boundary, without a geometric filling or
caller nonvanishing certificate.
-/
theorem boundarySum_nonnegative (center : Canonical) (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount)
    (positive : ∀ index, 0 < Triangle.determinant (coordinates (mesh.faces index).first)
      (coordinates (mesh.faces index).second) (coordinates (mesh.faces index).third)) :
    0 ≤ (mesh.boundary.map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates edge.start)
        (coordinates edge.finish)).doubledWinding).sum :=
  (triangleSum_nonnegative center coordinates mesh.faces positive).trans_eq
    (triangleSum_eq_boundarySum (Translated.translatedCoordinate center) coordinates mesh)

/-- One original positive face's winding is bounded by the same indexed table's complete winding sum.

The original bounded index selects its three retained segment readings.
Every other positive face contributes a nonnegative integer, including
queries on its edges or vertices, throughout the same finite table.
-/
private theorem triangleWinding_le_triangleSum (center : Canonical)
    (coordinates : Fin vertexCount → Canonical) (faces : Fin faceCount → OrientedTriangle vertexCount)
    (positive : ∀ index, 0 < Triangle.determinant (coordinates (faces index).first)
      (coordinates (faces index).second) (coordinates (faces index).third)) (selected : Fin faceCount) :
    (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces selected).first)
      (coordinates (faces selected).second)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces selected).second)
        (coordinates (faces selected).third)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces selected).third)
        (coordinates (faces selected).first)).doubledWinding ≤
      (List.ofFn fun index : Fin faceCount =>
        (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).first)
          (coordinates (faces index).second)).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).second)
          (coordinates (faces index).third)).doubledWinding +
        (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).third)
          (coordinates (faces index).first)).doubledWinding).sum := by
  have scalarBounds : ∀ (count : Nat) (values : Fin count → Int),
      (∀ index, 0 ≤ values index) →
        0 ≤ (List.ofFn values).sum ∧ ∀ selected, values selected ≤ (List.ofFn values).sum := by
    intro count
    induction count with
    | zero =>
        intro values _nonnegative
        exact ⟨Order.le_refl 0, fun selected => Fin.elim0 selected⟩
    | succ count previous =>
        intro values nonnegative
        have tail := previous (fun index : Fin count => values index.succ)
          (fun index => nonnegative index.succ)
        have totalRead : (List.ofFn values).sum =
            values 0 + (List.ofFn fun index : Fin count => values index.succ).sum :=
          congrArg List.sum (OfFn.Basic.ofFn_succ (function := values))
        refine ⟨(Order.add_nonneg (nonnegative 0) tail.1).trans_eq totalRead.symm, ?_⟩
        intro selected
        refine Fin.cases ?_ (fun index => ?_) selected
        · have bound := Order.add_le_add (Order.le_refl (values 0)) tail.1
          exact ((Int.add_zero (values 0)).symm.trans_le bound).trans_eq totalRead.symm
        · have bound := Order.add_le_add (nonnegative 0) (tail.2 index)
          exact ((Arithmetic.zero_add (values index.succ)).symm.trans_le bound).trans_eq totalRead.symm
  exact (scalarBounds faceCount
    (fun index =>
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).first)
        (coordinates (faces index).second)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).second)
        (coordinates (faces index).third)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (faces index).third)
        (coordinates (faces index).first)).doubledWinding)
    (fun index => (Coordinate.triangle_winding_bounds center (coordinates (faces index).first)
      (coordinates (faces index).second) (coordinates (faces index).third) (positive index)).1)).2 selected

/-- One original positive face's winding is bounded by its same retained triangulation's boundary winding.

The selected bounded face keeps its original three directed segments.
Nonnegativity of every other original face and exact incidence accounting
give the bound at every query, including edge and vertex contacts.
-/
theorem triangleWinding_le_boundarySum (center : Canonical) (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount)
    (positive : ∀ index, 0 < Triangle.determinant (coordinates (mesh.faces index).first)
      (coordinates (mesh.faces index).second) (coordinates (mesh.faces index).third)) (selected : Fin faceCount) :
    (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (mesh.faces selected).first)
      (coordinates (mesh.faces selected).second)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (mesh.faces selected).second)
        (coordinates (mesh.faces selected).third)).doubledWinding +
      (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates (mesh.faces selected).third)
        (coordinates (mesh.faces selected).first)).doubledWinding ≤
      (mesh.boundary.map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate center) (coordinates edge.start)
          (coordinates edge.finish)).doubledWinding).sum :=
  (triangleWinding_le_triangleSum center coordinates mesh.faces positive selected).trans_eq
    (triangleSum_eq_boundarySum (Translated.translatedCoordinate center) coordinates mesh)

end Purelib.Polynomial.Winding.Polygon.Basic
