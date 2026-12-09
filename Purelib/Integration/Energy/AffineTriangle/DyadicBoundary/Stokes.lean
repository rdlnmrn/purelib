module

public import Purelib.Integration.Energy.AffineTriangle.DyadicBoundary
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.List.Flatten
import Purelib.Tactic.Ring

/-! # Exact finite Stokes for the original directed dyadic edge readings -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Stokes (OrientedEdge OrientedTriangle Triangulation PrimitivePoint)

/-- Fold the original directed edges using one supplied scalar edge reading. -/
private def edgeSum {vertices : Nat} (weight : OrientedEdge vertices → Rational) :
    List (OrientedEdge vertices) → Rational
  | [] => 0
  | edge :: rest => weight edge + edgeSum weight rest

/-- Adjacent swaps preserve the same retained oriented scalar readings. -/
private theorem edgeSum_reordering {vertices : Nat} (weight : OrientedEdge vertices → Rational)
    {left right : List (OrientedEdge vertices)} (same : Stokes.EdgeReordering left right) :
    edgeSum weight left = edgeSum weight right := by
  induction same with
  | nil => rfl
  | cons edge _ previous => exact congrArg (weight edge + ·) previous
  | swap first second rest => dsimp only [edgeSum]; ring1
  | trans _ _ first last => exact first.trans last

/-- The finite scalar edge sum shares literal concatenation. -/
private theorem edgeSum_append {vertices : Nat} (weight : OrientedEdge vertices → Rational)
    (first last : List (OrientedEdge vertices)) :
    edgeSum weight (first ++ last) = edgeSum weight first + edgeSum weight last := by
  induction first with
  | nil => dsimp only [List.nil_append, edgeSum]; ring1
  | cons edge rest previous =>
    simp only [List.cons_append, edgeSum, previous]
    ring1

/-- Reversing the list order preserves each occurrence's orientation and weight. -/
private theorem edgeSum_reverse {vertices : Nat} (weight : OrientedEdge vertices → Rational)
    (edges : List (OrientedEdge vertices)) : edgeSum weight edges.reverse = edgeSum weight edges := by
  induction edges with
  | nil => rfl
  | cons edge rest previous =>
    rw [List.Reverse.reverse_cons, edgeSum_append, previous]
    dsimp only [edgeSum]
    ring1

/-- Every original paired internal edge cancels with the same opposite reading. -/
private theorem edgeSum_pairs_zero {vertices : Nat} (weight : OrientedEdge vertices → Rational)
    (opposite : ∀ edge, weight edge.reverse = -weight edge)
    (edges : List (OrientedEdge vertices)) : edgeSum weight (Stokes.pairedEdgeOccurrences edges) = 0 := by
  induction edges with
  | nil => rfl
  | cons edge rest previous =>
    simp only [Stokes.pairedEdgeOccurrences, edgeSum, opposite edge, previous]
    ring1

/-- Bounded original edge families retain the same summed readings. -/
private theorem edgeSum_ofFn {vertices count : Nat} (weight : OrientedEdge vertices → Rational)
    (edges : Fin count → OrientedEdge vertices) : edgeSum weight (List.ofFn edges) =
      sumFin (fun index => weight (edges index)) := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [List.OfFn.Basic.ofFn_succ, sumFin_succ]
    exact congrArg (_ + ·) (previous _)

/-- The original face order sums its literal flattened edge occurrences. -/
private theorem edgeSum_flatten {vertices faces : Nat} (weight : OrientedEdge vertices → Rational)
    (triangles : Fin faces → OrientedTriangle vertices) :
    edgeSum weight (Stokes.triangleEdgeOccurrences triangles) =
      sumFin (fun index => edgeSum weight (triangles index).boundary) := by
  induction faces with
  | zero => rfl
  | succ faces previous =>
    unfold Stokes.triangleEdgeOccurrences
    rw [List.OfFn.Basic.ofFn_succ, List.Flatten.flatMap_cons, edgeSum_append, sumFin_succ]
    exact congrArg (_ + ·) (previous _)

/-- Dyadic readings of actual faces equal the reversed original boundary readings at the same depth.

The original triangulation supplies the oriented incidence. Common auxiliary
depth and reversal cancel every original internal edge exactly. The retained
bounded perimeter family displays the original boundary occurrences.
-/
public theorem dyadicTriangleBoundaryEnergy_sum_eq_reversed_boundary {vertices faces count : Nat}
    (mesh : Triangulation vertices faces) (coordinates : Fin vertices → Canonical)
    (read : Canonical → PrimitivePoint) (depth : Nat) (edges : Fin count → OrientedEdge vertices)
    (boundary : mesh.boundary = (List.ofFn edges).reverse.map OrientedEdge.reverse) :
    sumFin (fun index =>
      let face := mesh.faces index
      dyadicTriangleBoundaryEnergy read (coordinates face.first) (coordinates face.second)
        (coordinates face.third) depth) =
      sumFin (fun index =>
        let edge := edges index
        dyadicEdgeEnergy read (coordinates edge.finish) (coordinates edge.start) depth) := by
  let weight := fun edge : OrientedEdge vertices => dyadicEdgeEnergy read
    (coordinates edge.start) (coordinates edge.finish) depth
  have faceRead (face : OrientedTriangle vertices) :
      dyadicTriangleBoundaryEnergy read (coordinates face.first) (coordinates face.second)
        (coordinates face.third) depth = edgeSum weight face.boundary := by
    unfold dyadicTriangleBoundaryEnergy OrientedTriangle.boundary
    dsimp only [edgeSum, weight]
    ring1
  have opposite (edge : OrientedEdge vertices) : weight edge.reverse = -weight edge :=
    dyadicEdgeEnergy_reverse read _ _ depth
  have seam := (edgeSum_reordering weight mesh.incidence).trans (edgeSum_append weight mesh.boundary _)
  have remove : edgeSum weight (Stokes.triangleEdgeOccurrences mesh.faces) = edgeSum weight mesh.boundary :=
    seam.trans ((congrArg (edgeSum weight mesh.boundary + ·)
      (edgeSum_pairs_zero weight opposite mesh.internalEdges)).trans (by ring1))
  have outside : edgeSum weight mesh.boundary = sumFin (fun index => weight (edges index).reverse) := by
    rw [boundary, List.Reverse.map_reverse, edgeSum_reverse, List.OfFn.Basic.map_ofFn, edgeSum_ofFn]
    rfl
  exact ((sumFin_congr (fun index => faceRead (mesh.faces index))).trans
    ((edgeSum_flatten weight mesh.faces).symm.trans remove)).trans outside

end Purelib.Integration.Energy.AffineTriangle
