module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Membership
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Positive original face sources of a cut contact -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveBoundary (boundaryOwner)
open SewnPrimitiveBoundary.TriangleEdgeOwner (find head)
open SewnPrimitiveFaces (corner)

variable {vertices count : Nat} {faces : Fin count → OrientedTriangle vertices}

/-- The first-triangle reader keeps the cyclic order of its original corners. -/
private theorem head_last (edge : OrientedEdge vertices) (triangle : OrientedTriangle vertices)
    (tail : List (OrientedTriangle vertices)) (member : edge ∈ triangle.boundary) :
    let selected := head triangle tail member
    selected.last = cyclicSuccessor (by decide) selected.first := by
  unfold head
  split
  · rfl
  · split <;> rfl

/-- Skipping a triangle preserves the cyclic order of the chosen original corners. -/
private theorem find_last (edge : OrientedEdge vertices) :
    ∀ (triangles : List (OrientedTriangle vertices))
      (member : edge ∈ triangles.flatMap OrientedTriangle.boundary),
    let selected := find edge triangles member
    selected.last = cyclicSuccessor (by decide) selected.first
  | [], member => (List.not_mem_nil member).elim
  | triangle :: tail, member => by
      change
        (let selected :=
          if inside : edge ∈ triangle.boundary then head triangle tail inside
          else (find edge tail ((Membership.mem_append.mp member).resolve_left inside)).prepend triangle
         selected.last = cyclicSuccessor (by decide) selected.first)
      split
      · rename_i inside
        exact head_last edge triangle tail inside
      · rename_i outside
        exact find_last edge tail ((Membership.mem_append.mp member).resolve_left outside)

/-- The selected cut-boundary source uses the next corner of its original triangle. -/
public theorem boundarySource_last {indices : List (Fin count)} {boundary : List (OrientedEdge vertices)}
    (patch : CutPatch faces indices boundary) (edge : OrientedEdge patch.count) (member : edge ∈ patch.boundary) :
    let source := TriangleEdgeOwner.sourceEdge (boundaryOwner patch edge member)
    source.last = cyclicSuccessor (by decide) source.first :=
  find_last edge patch.triangles _

/-- Exhaust the three original bounded side indices of an oriented triangle. -/
private theorem side_cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)
  | ⟨index + 3, bound⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 3 index) bound).elim

namespace SourceEdge

/-- The ordered cyclic corners project to the original positive triangle side. -/
public theorem project_eq_edge (source : SourceEdge count)
    (cyclic : source.last = cyclicSuccessor (by decide) source.first) :
    source.project faces = (faces source.source).edge source.first := by
  let triangle := faces source.source
  change (⟨corner triangle source.first, corner triangle source.last⟩ : OrientedEdge vertices) =
    triangle.edge source.first
  rewrite [cyclic]
  obtain first | second | third := side_cases source.first
  · rewrite [first]; rfl
  · rewrite [second]; rfl
  · rewrite [third]; rfl

/-- A positive projected side identifies its original source and corners under directed-side uniqueness. -/
public theorem eq_of_native_project (source target : SourceEdge count)
    (sourceCyclic : source.last = cyclicSuccessor (by decide) source.first)
    (targetCyclic : target.last = cyclicSuccessor (by decide) target.first)
    (unique : (faces source.source).edge source.first = (faces target.source).edge target.first →
      source.source = target.source ∧ source.first = target.first)
    (same : source.project faces = target.project faces) : source = target := by
  obtain ⟨sameFace, sameFirst⟩ := unique
    ((source.project_eq_edge sourceCyclic).symm.trans (same.trans (target.project_eq_edge targetCyclic)))
  have sameLast := sourceCyclic.trans ((congrArg (cyclicSuccessor (by decide)) sameFirst).trans targetCyclic.symm)
  cases source
  cases target
  cases sameFace
  cases sameFirst
  cases sameLast
  rfl

end SourceEdge

namespace SourceContact

/-- Exchanging the two original signed sources preserves their squared mismatch. -/
private theorem mismatch_eq_of_swapped_sources (first last : SourceContact faces)
    (left : first.left = last.right) (right : first.right = last.left) (values : Fin count → PrimitiveValues 3) :
    first.mismatch values = last.mismatch values := by
  let increment := fun source => SourceEdge.increment source values
  exact congrArg Purelib.Data.Gaussian.Norm.Basic.normSq
    ((congrArg₂ (· + ·) (congrArg increment left) (congrArg increment right)).trans
      (Purelib.Data.Gaussian.Basic.add_comm (increment last.right) (increment last.left)))

variable {firstIndices secondIndices : List (Fin count)} {firstBoundary secondBoundary : List (OrientedEdge vertices)}
  {first : CutPatch faces firstIndices firstBoundary} {second : CutPatch faces secondIndices secondBoundary}
  {firstBase : BoundarySplit firstBoundary} {secondBase : BoundarySplit secondBoundary}

/-- The cut seam uses the original cyclic corner order on both of its saved triangle sources. -/
public theorem ofSeam_cyclic (seam : CutPatch.Seam first second firstBase secondBase)
    (opposite : secondBase.edge = firstBase.edge.reverse) :
    let actual := SourceContact.ofSeam seam opposite
    actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first :=
  ⟨boundarySource_last first seam.firstLift.split.edge seam.firstLift.split.edge_mem,
    boundarySource_last second seam.secondLift.split.edge seam.secondLift.split.edge_mem⟩

/-- Two positive contacts with the same directed source edge have the same squared mismatch.

The original face and side are recovered from each directed occurrence.
Either orientation may match. Swapping the two complete increments
leaves their squared mismatch unchanged.
-/
public theorem mismatch_eq_of_projected_side (actual paid : SourceContact faces)
    (actualLeft : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (actualRight : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (paidLeft : paid.left.last = cyclicSuccessor (by decide) paid.left.first)
    (paidRight : paid.right.last = cyclicSuccessor (by decide) paid.right.first)
    (unique : ∀ (left right : Fin count) (leftSide rightSide : Fin 3),
      (faces left).edge leftSide = (faces right).edge rightSide → left = right ∧ leftSide = rightSide)
    (values : Fin count → PrimitiveValues 3) :
    actual.left.project faces = paid.left.project faces ∨ actual.left.project faces = paid.right.project faces →
      actual.mismatch values = paid.mismatch values := by
  intro matched
  cases matched with
  | inl left =>
    have right := actual.opposite.trans ((congrArg OrientedEdge.reverse left).trans paid.opposite.symm)
    have leftSource := SourceEdge.eq_of_native_project actual.left paid.left actualLeft paidLeft
      (unique actual.left.source paid.left.source actual.left.first paid.left.first) left
    have rightSource := SourceEdge.eq_of_native_project actual.right paid.right actualRight paidRight
      (unique actual.right.source paid.right.source actual.right.first paid.right.first) right
    let increment := fun source => SourceEdge.increment source values
    exact congrArg Purelib.Data.Gaussian.Norm.Basic.normSq
      (congrArg₂ (· + ·) (congrArg increment leftSource) (congrArg increment rightSource))
  | inr left =>
    have reverseRight : (paid.right.project faces).reverse = paid.left.project faces :=
      (congrArg OrientedEdge.reverse paid.opposite).trans (paid.left.project faces).reverse_reverse
    have right := actual.opposite.trans ((congrArg OrientedEdge.reverse left).trans reverseRight)
    have leftSource := SourceEdge.eq_of_native_project actual.left paid.right actualLeft paidRight
      (unique actual.left.source paid.right.source actual.left.first paid.right.first) left
    have rightSource := SourceEdge.eq_of_native_project actual.right paid.left actualRight paidLeft
      (unique actual.right.source paid.left.source actual.right.first paid.left.first) right
    exact mismatch_eq_of_swapped_sources actual paid leftSource rightSource values

/-- A cut seam and a paid positive contact have the same mismatch when their projected edges agree.

The directed side of the actual cut determines its original triangle and
ordered corners. Agreement may follow the paid left or right direction.
The case with reversed order uses the same two increments in swapped order.
-/
public theorem ofSeam_mismatch_eq (seam : CutPatch.Seam first second firstBase secondBase)
    (opposite : secondBase.edge = firstBase.edge.reverse) (paid : SourceContact faces)
    (paidLeft : paid.left.last = cyclicSuccessor (by decide) paid.left.first)
    (paidRight : paid.right.last = cyclicSuccessor (by decide) paid.right.first)
    (unique : ∀ (left right : Fin count) (leftSide rightSide : Fin 3),
      (faces left).edge leftSide = (faces right).edge rightSide → left = right ∧ leftSide = rightSide)
    (values : Fin count → PrimitiveValues 3) :
    let actual := SourceContact.ofSeam seam opposite
    actual.left.project faces = paid.left.project faces ∨ actual.left.project faces = paid.right.project faces →
    actual.mismatch values = paid.mismatch values := by
  let actual := SourceContact.ofSeam seam opposite
  have order := ofSeam_cyclic seam opposite
  exact mismatch_eq_of_projected_side actual paid order.1 order.2 paidLeft paidRight unique values

end SourceContact

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
