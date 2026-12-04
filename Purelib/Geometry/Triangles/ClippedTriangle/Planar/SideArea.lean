module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SidePartition
public import Purelib.Geometry.Polygons.SignedArea.BoxChains
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Algebra.Group.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-! # Area of the original exposed side banks

The deterministic side positions retain original exposed occurrences, including
repeated and degenerate ones. Their four ordered banks regroup the exposed fold.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh (CoordinateTriangulation)

/-- The original indexed edges in one deterministic side-position bank. -/
@[expose] def FilteredIncidence.sideEdges {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) :=
  (work.sidePositions boundary).map (fun position => edge cornerIndex (work.exposedAt position))

private theorem sidePositions_disjoint {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) {a b : Fin 4} (different : a ≠ b)
    (x : Fin work.exposedSides.length) (hx : x ∈ work.sidePositions a)
    (y : Fin work.exposedSides.length) (hy : y ∈ work.sidePositions b) : x ≠ y := by
  intro equal
  cases equal
  have first := (work.mem_sidePositions a x).mp hx
  have second := (work.mem_sidePositions b x).mp hy
  exact different (first.symm.trans second)

private theorem sidePositions_partition {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    List.Perm (List.ofFn fun i : Fin work.exposedSides.length => i)
      (work.sidePositions 0 ++ (work.sidePositions 1 ++ (work.sidePositions 2 ++ work.sidePositions 3))) := by
  apply Permutation.of_nodup_mem_iff
  · exact OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)
  · apply Nodup.nodup_append (work.sidePositions_nodup 0)
    · apply Nodup.nodup_append (work.sidePositions_nodup 1)
      · apply Nodup.nodup_append (work.sidePositions_nodup 2) (work.sidePositions_nodup 3)
        exact sidePositions_disjoint work (by decide)
      · intro x hx y hy
        rcases Membership.mem_append.mp hy with hy | hy
        · exact sidePositions_disjoint work (by decide) x hx y hy
        · exact sidePositions_disjoint work (by decide) x hx y hy
    · intro x hx y hy
      rcases Membership.mem_append.mp hy with hy | hy
      · exact sidePositions_disjoint work (by decide) x hx y hy
      · rcases Membership.mem_append.mp hy with hy | hy
        · exact sidePositions_disjoint work (by decide) x hx y hy
        · exact sidePositions_disjoint work (by decide) x hx y hy
  · intro index
    constructor
    · intro _
      obtain ⟨side, member, _⟩ := work.sidePositions_unique index
      revert member
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
      · intro h; exact Membership.mem_append.mpr (Or.inl h)
      · intro h; exact Membership.mem_append.mpr (Or.inr (Membership.mem_append.mpr (Or.inl h)))
      · intro h
        exact Membership.mem_append.mpr (Or.inr (Membership.mem_append.mpr
          (Or.inr (Membership.mem_append.mpr (Or.inl h)))))
      · intro h
        exact Membership.mem_append.mpr (Or.inr (Membership.mem_append.mpr
          (Or.inr (Membership.mem_append.mpr (Or.inr h)))))
    · intro _
      exact OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩

/-- The exposed edge sum is the sum of the four original ordered side banks. -/
theorem FilteredIncidence.exposed_eq_sideEdges {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.exposedSides.map (edge cornerIndex)) =
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.sideEdges 0 ++ (work.sideEdges 1 ++ (work.sideEdges 2 ++ work.sideEdges 3))) := by
  apply CoordinateBoundary.edgeSum_reordering
  apply Purelib.Topology.Polygon.Stokes.EdgeReordering.ofPermutation
  have perm := Permutation.map (fun i => edge cornerIndex (work.exposedAt i)) (sidePositions_partition work)
  rw [OfFn.Basic.map_ofFn] at perm
  change List.Perm (List.ofFn (edge cornerIndex ∘ fun i => work.exposedAt i)) _ at perm
  rw [← (OfFn.Basic.map_ofFn (function := fun i => work.exposedAt i)
    (transform := edge cornerIndex)), work.exposedAt_readback] at perm
  rw [Map.map_append, Map.map_append, Map.map_append] at perm
  exact perm

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
private theorem sideEdges_support {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) (boundary : Fin 4)
    (e) (member : e ∈ work.sideEdges boundary) :
    sideDistance box boundary (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves) e.start) = 0 ∧
    sideDistance box boundary (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves) e.finish) = 0 := by
  obtain ⟨position, inBank, equal⟩ := Map.mem_map.mp member
  cases equal
  have readback := edge_coordinates cornerIndex _ cornerIndex_coordinates (work.exposedAt position)
  have supported := work.sidePositions_support proper boundary position inBank
  exact ⟨(congrArg (fun pair => sideDistance box boundary pair.1) readback).trans supported.1,
    (congrArg (fun pair => sideDistance box boundary pair.2) readback).trans supported.2⟩

/-- The bottom bank reads as its signed horizontal displacement. -/
theorem FilteredIncidence.bottom_displacement {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)) (work.sideEdges 0) =
      -box.yLower * IntervalFlux.displacement ((work.sideEdges 0).map (fun e =>
        ((CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.start).re,
         (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.finish).re))) / 2 := by
  apply BoxChains.horizontal_displacement
  intro e member
  have h := sideEdges_support work proper 0 e member
  have first := (sideDistance_bottom box _).symm.trans h.1
  have last := (sideDistance_bottom box _).symm.trans h.2
  exact ⟨Purelib.Algebra.Group.eq_of_sub_eq_zero first,
    Purelib.Algebra.Group.eq_of_sub_eq_zero last⟩

/-- The right bank reads as its signed vertical displacement. -/
theorem FilteredIncidence.right_displacement {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)) (work.sideEdges 1) =
      box.xUpper * IntervalFlux.displacement ((work.sideEdges 1).map (fun e =>
        ((CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.start).im,
         (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.finish).im))) / 2 := by
  apply BoxChains.vertical_displacement
  intro e member
  have h := sideEdges_support work proper 1 e member
  have first := (sideDistance_right box _).symm.trans h.1
  have last := (sideDistance_right box _).symm.trans h.2
  exact ⟨(Purelib.Algebra.Group.eq_of_sub_eq_zero first).symm,
    (Purelib.Algebra.Group.eq_of_sub_eq_zero last).symm⟩

/-- The top bank reads as its signed horizontal displacement. -/
theorem FilteredIncidence.top_displacement {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)) (work.sideEdges 2) =
      -box.yUpper * IntervalFlux.displacement ((work.sideEdges 2).map (fun e =>
        ((CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.start).re,
         (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.finish).re))) / 2 := by
  apply BoxChains.horizontal_displacement
  intro e member
  have h := sideEdges_support work proper 2 e member
  have first := (sideDistance_top box _).symm.trans h.1
  have last := (sideDistance_top box _).symm.trans h.2
  exact ⟨(Purelib.Algebra.Group.eq_of_sub_eq_zero first).symm,
    (Purelib.Algebra.Group.eq_of_sub_eq_zero last).symm⟩

/-- The left bank reads as its signed vertical displacement. -/
theorem FilteredIncidence.left_displacement {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)) (work.sideEdges 3) =
      box.xLower * IntervalFlux.displacement ((work.sideEdges 3).map (fun e =>
        ((CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.start).im,
         (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices
          (boxLineSequence box original).leaves) e.finish).im))) / 2 := by
  apply BoxChains.vertical_displacement
  intro e member
  have h := sideEdges_support work proper 3 e member
  have first := (sideDistance_left box _).symm.trans h.1
  have last := (sideDistance_left box _).symm.trans h.2
  exact ⟨Purelib.Algebra.Group.eq_of_sub_eq_zero first,
    Purelib.Algebra.Group.eq_of_sub_eq_zero last⟩

/-- The four signed, fixed-coordinate-weighted displacement folds of the original side banks. -/
@[expose] def FilteredIncidence.sideArea {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) :=
  let coordinates := CoordinateTriangulation.vertexAt
    (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves)
  let horizontal := fun side => IntervalFlux.displacement ((work.sideEdges side).map
    (fun e => ((coordinates e.start).re, (coordinates e.finish).re)))
  let vertical := fun side => IntervalFlux.displacement ((work.sideEdges side).map
    (fun e => ((coordinates e.start).im, (coordinates e.finish).im)))
  show Purelib.Data.Rat.Fraction.Rational from
  -box.yLower * horizontal 0 / 2 + (box.xUpper * vertical 1 / 2 +
    (-box.yUpper * horizontal 2 / 2 + box.xLower * vertical 3 / 2))

/-- The exposed original occurrence fold is exactly the four side displacements.

No side chain or coverage is assumed; every position, including a degenerate
leaf side, occurs in exactly one of the ordered banks.
-/
theorem FilteredIncidence.exposed_eq_sideArea {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (proper : box.Proper) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
      (CoordinateTriangulation.triangleVertices (boxLineSequence box original).leaves))
      (work.exposedSides.map (edge cornerIndex)) = work.sideArea := by
  rw [work.exposed_eq_sideEdges, CoordinateBoundary.edgeSum_append,
    CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append,
    work.bottom_displacement proper, work.right_displacement proper,
    work.top_displacement proper, work.left_displacement proper]
  rfl

/-- An empty original boundary block makes the clipped cell area its four side folds.

The same retained incidence supplies both the boundary and exposed sides. This
applies to any proper original box without assuming geometric coverage.
-/
theorem FilteredIncidence.cellArea_eq_sideArea_of_boundarySides_eq_nil
    {box : Box} {original : CoordinateTriangle} (work : FilteredIncidence box original)
    (proper : box.Proper) (empty : work.boundarySides = []) :
    cellArea box original = work.sideArea := by
  have area := work.cellArea_eq_boundary proper
  rw [empty, List.nil_append] at area
  exact area.trans (work.exposed_eq_sideArea proper)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
