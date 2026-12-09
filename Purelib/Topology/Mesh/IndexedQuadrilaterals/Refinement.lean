module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Family
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.Reverse
import Purelib.Topology.Mesh.RetracingWords
public import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Tactic.QuotientFreeOmega

/-! Retained side refinements use the original triangle fans and selected
seam constructors. Two-sided fans join unequal row words without adding
boundary vertices; exact row-pair sewing assembles their original faces
into one triangulation. No new sewing datatype is introduced. -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Mesh
open Purelib.Data.Vector (DependentVector)

/-- The original directed outer side with its retained intermediate vertex labels. -/
@[expose] public def outerChain {count : Nat} (first last : Fin count) :
    List (Fin count) → List (Stokes.OrientedEdge count)
  | [] => [⟨first, last⟩]
  | next :: remaining => ⟨first, next⟩ :: outerChain next last remaining

/-- The actual first-triangle subdivision preserves the original ordered triangle at depth zero. -/
@[expose] public def outerFaces {count : Nat} (first last inner : Fin count) :
    (middle : List (Fin count)) → Fin (middle.length + 1) → Stokes.OrientedTriangle count
  | [], _ => ⟨first, last, inner⟩
  | next :: _, ⟨0, _⟩ => ⟨first, next, inner⟩
  | next :: remaining, ⟨index + 1, bound⟩ =>
      outerFaces next last inner remaining ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The checked fan's boundary frame retains the original leaf frame and the sewn radial frame. -/
private def outerFaceBoundary {count : Nat} (first last inner : Fin count) :
    List (Fin count) → List (Stokes.OrientedEdge count)
  | [] => (⟨first, last, inner⟩ : Stokes.OrientedTriangle count).boundary
  | next :: remaining => ⟨inner, first⟩ ::
      (outerChain first last (next :: remaining) ++ [⟨last, inner⟩])

/-- An actual checked first-triangle fan with its exact face order and selected radial seams. -/
private def OuterFacePatch {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount)
    (first last inner : Fin vertexCount) (middle : List (Fin vertexCount))
    (indices : Fin (middle.length + 1) → Fin faceCount) : Type :=
  {patch : SewnPatch faces //
    patch.boundary = outerFaceBoundary first last inner middle ∧
    patch.seams = middle.map (fun vertex => (⟨vertex, inner⟩ : Stokes.OrientedEdge vertexCount)) ∧
    patch.faceIndices = List.ofFn indices}

/-- Select the same old closing radial side from either exact retained fan boundary frame. -/
private def outerRadialSplit {vertexCount faceCount : Nat}
    {faces : Fin faceCount → Stokes.OrientedTriangle vertexCount}
    {first last inner : Fin vertexCount} {middle : List (Fin vertexCount)}
    {indices : Fin (middle.length + 1) → Fin faceCount}
    (fan : OuterFacePatch faces first last inner middle indices) :
    {split : BoundarySplit fan.val.boundary //
      split.edge = (⟨inner, first⟩ : Stokes.OrientedEdge vertexCount) ∧
      split.rest = outerChain first last middle ++ [⟨last, inner⟩]} := by
  cases middle with
  | nil =>
      let split : BoundarySplit fan.val.boundary :=
        ⟨[⟨first, last⟩, ⟨last, inner⟩], ⟨inner, first⟩, [], fan.property.1⟩
      exact ⟨split, rfl, rfl⟩
  | cons next remaining =>
      let after := fan.val.boundary.tail
      have retained : after = outerChain first last (next :: remaining) ++ [⟨last, inner⟩] :=
        congrArg List.tail fan.property.1
      let split : BoundarySplit fan.val.boundary :=
        ⟨[], ⟨inner, first⟩, after,
          fan.property.1.trans
            (congrArg (List.cons (⟨inner, first⟩ : Stokes.OrientedEdge vertexCount)) retained.symm)⟩
      exact ⟨split, rfl, (List.Append.append_nil _).trans retained⟩

/-- Sew the actual outer subtriangles internally while preserving each original ordered vertex triple. -/
private def prepareOuterFacePatch {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount)
    (first last inner : Fin vertexCount) :
    (middle : List (Fin vertexCount)) →
    (indices : Fin (middle.length + 1) → Fin faceCount) →
    (∀ index, faces (indices index) = outerFaces first last inner middle index) →
      OuterFacePatch faces first last inner middle indices
  | [], indices, reading => by
      let patch := SewnPatch.triangle faces (indices ⟨0, Nat.zero_lt_succ _⟩)
      refine ⟨patch, congrArg Stokes.OrientedTriangle.boundary (reading ⟨0, Nat.zero_lt_succ _⟩), rfl, ?_⟩
      rewrite [List.OfFn.Basic.ofFn_succ, List.ofFn_zero]
      rfl
  | next :: remaining, indices, reading => by
      let head := SewnPatch.triangle faces (indices ⟨0, Nat.zero_lt_succ _⟩)
      let tail := prepareOuterFacePatch faces next last inner remaining
        (fun index => indices index.succ) (fun index => reading index.succ)
      have headBoundary : head.boundary =
          [⟨first, next⟩, ⟨next, inner⟩, ⟨inner, first⟩] :=
        congrArg Stokes.OrientedTriangle.boundary (reading ⟨0, Nat.zero_lt_succ _⟩)
      let firstSplit : BoundarySplit head.boundary :=
        ⟨[⟨first, next⟩], ⟨next, inner⟩, [⟨inner, first⟩], headBoundary⟩
      let lastSplit := outerRadialSplit tail
      have opposite : lastSplit.val.edge = firstSplit.edge.reverse := lastSplit.property.1
      let patch := head.sew tail.val firstSplit lastSplit.val opposite
      refine ⟨patch, ?_, ?_, ?_⟩
      · change [⟨inner, first⟩, ⟨first, next⟩] ++ lastSplit.val.rest = _
        rewrite [lastSplit.property.2]
        rfl
      · change ⟨next, inner⟩ :: tail.val.seams =
          ⟨next, inner⟩ :: remaining.map (fun vertex => (⟨vertex, inner⟩ : Stokes.OrientedEdge vertexCount))
        exact congrArg (List.cons ⟨next, inner⟩) tail.property.2.1
      · change indices ⟨0, Nat.zero_lt_succ _⟩ :: tail.val.faceIndices = List.ofFn indices
        exact (congrArg (List.cons (indices ⟨0, Nat.zero_lt_succ _⟩)) tail.property.2.2).trans
          List.OfFn.Basic.ofFn_succ.symm

/-- A materialized outer-refined quadrilateral with its actual checked triangle sewing.

The original first/second/third/fourth labels are retained. Only the outer
first-to-second side gains intermediate vertices. The second original
triangle and the entire third-to-fourth inner edge remain unchanged.
-/
@[expose] public def OuterRefinement {vertexCount : Nat} (quad : IndexedQuadrilateral vertexCount)
    (middle : List (Fin vertexCount)) : Type :=
  (bank : Data.Vector (Stokes.OrientedTriangle vertexCount) (middle.length + 2)) ×
  {patch : SewnPatch (fun index => bank index) //
    (∀ index : Fin (middle.length + 1),
      bank index.castSucc = outerFaces quad.first quad.second quad.third middle index) ∧
    bank (Fin.last (middle.length + 1)) =
      (⟨quad.first, quad.third, quad.fourth⟩ : Stokes.OrientedTriangle vertexCount) ∧
    patch.boundary = outerChain quad.first quad.second middle ++
      [⟨quad.second, quad.third⟩, ⟨quad.third, quad.fourth⟩, ⟨quad.fourth, quad.first⟩] ∧
    patch.seams = (⟨quad.third, quad.first⟩ : Stokes.OrientedEdge vertexCount) ::
      middle.map (fun vertex => (⟨vertex, quad.third⟩ : Stokes.OrientedEdge vertexCount)) ∧
    patch.faceIndices = List.ofFn (fun index => index)}

/-- Construct the actual refined first faces and sew them to the same unchanged second triangle.

The face bank is materialized once. Original triangle leaves and exact
boundary-position joins build the cut patch, incidence and assembly
internally. No rotation operation or supplied topology certificate is used.
-/
public def refineOuter {vertexCount : Nat} (quad : IndexedQuadrilateral vertexCount)
    (middle : List (Fin vertexCount)) : OuterRefinement quad middle := by
  let first := quad.first
  let second := quad.second
  let third := quad.third
  let fourth := quad.fourth
  let frontCount := middle.length + 1
  let make : Fin (frontCount + 1) → Stokes.OrientedTriangle vertexCount := fun index =>
    if front : index.val < frontCount then
      outerFaces first second third middle ⟨index.val, front⟩
    else ⟨first, third, fourth⟩
  let bank := Vector.Basic.vectorOfFn make
  have frontRead : ∀ index : Fin (middle.length + 1),
      bank index.castSucc = outerFaces first second third middle index := by
    intro index
    exact (Vector.Basic.vectorOfFn_apply make index.castSucc).trans (dite_eq_left index.isLt)
  let fan := prepareOuterFacePatch (fun index => bank index) first second third middle
    (fun index => index.castSucc) frontRead
  let lastIndex : Fin (middle.length + 2) := Fin.last (middle.length + 1)
  have lastRead : bank lastIndex = (⟨first, third, fourth⟩ : Stokes.OrientedTriangle vertexCount) :=
    (Vector.Basic.vectorOfFn_apply make lastIndex).trans (dite_eq_right (Nat.lt_irrefl _))
  let last := SewnPatch.triangle (fun index => bank index) lastIndex
  let firstSplit := outerRadialSplit fan
  let lastSplit : BoundarySplit last.boundary :=
    ⟨[], ⟨first, third⟩, [⟨third, fourth⟩, ⟨fourth, first⟩],
      congrArg Stokes.OrientedTriangle.boundary lastRead⟩
  have opposite : lastSplit.edge = firstSplit.val.edge.reverse :=
    (congrArg Stokes.OrientedEdge.reverse firstSplit.property.1).symm
  let patch := fan.val.sew last firstSplit.val lastSplit opposite
  refine ⟨bank, patch, frontRead, lastRead, ?_, ?_, ?_⟩
  · change firstSplit.val.rest ++ [⟨third, fourth⟩, ⟨fourth, first⟩] = _
    rewrite [firstSplit.property.2]
    exact List.Append.append_assoc _ _ _
  · change firstSplit.val.edge :: (fan.val.seams ++ []) = _
    exact congrArg₂ List.cons firstSplit.property.1
      ((List.Append.append_nil _).trans fan.property.2.1)
  · change fan.val.faceIndices ++ [lastIndex] = List.ofFn (fun index => index)
    exact (congrArg (fun indices => indices ++ [lastIndex]) fan.property.2.2).trans
      (List.OfFn.Basic.ofFn_succ_last (function := fun index : Fin (middle.length + 2) => index)).symm

/-- An ordered side keeps its two bounded endpoint labels and every original intermediate label. -/
public abbrev SideWord (count : Nat) := Fin count × Fin count × List (Fin count)

namespace SideWord

/-- Read the original complete directed side word. -/
@[expose] public def edges {count : Nat} (side : SideWord count) := outerChain side.1 side.2.1 side.2.2

/-- Read every retained side vertex in its original order, including both endpoint occurrences. -/
@[expose] public def vertices {count : Nat} (side : SideWord count) : List (Fin count) :=
  side.1 :: (side.2.2 ++ [side.2.1])

/-- Construct an ordered side from the complete original bounded vertex table. -/
public def ofFn {count length : Nat} (two : 2 ≤ length) (labels : Fin length → Fin count) : SideWord count :=
  let first : Fin length := ⟨0, (by decide : 0 < 2).trans_le two⟩
  let last : Fin length := ⟨length - 1, Nat.sub_lt first.isLt (by decide)⟩
  let middle := List.ofFn (fun position : Fin (length - 2) =>
    labels ⟨position.val + 1, by have bound := position.isLt; omega0⟩)
  ⟨labels first, labels last, middle⟩

/-- The constructed side retains the original first bounded vertex label. -/
public theorem ofFn_first {count length : Nat} (two : 2 ≤ length) (labels : Fin length → Fin count) :
    (ofFn two labels).1 = labels ⟨0, (by decide : 0 < 2).trans_le two⟩ := by rfl

/-- The constructed side retains the original final bounded vertex label. -/
public theorem ofFn_last {count length : Nat} (two : 2 ≤ length) (labels : Fin length → Fin count) :
    (ofFn two labels).2.1 =
      labels ⟨length - 1, Nat.sub_lt ((by decide : 0 < 2).trans_le two) (by decide)⟩ := by rfl

/-- The original complete vertex word is retained literally by side construction. -/
public theorem ofFn_vertices {count length : Nat} (two : 2 ≤ length) (labels : Fin length → Fin count) :
    (ofFn two labels).vertices = List.ofFn labels := by
  cases length with
  | zero => exact (Nat.not_succ_le_zero _ two).elim
  | succ length =>
      cases length with
      | zero =>
          have impossible : False := by omega0
          exact impossible.elim
      | succ length =>
          change labels ⟨0, _⟩ ::
            (List.ofFn (fun position : Fin length => labels ⟨position.val + 1, _⟩) ++
              [labels ⟨length + 1, _⟩]) = List.ofFn labels
          exact (congrArg (List.cons (labels ⟨0, Nat.zero_lt_succ _⟩))
            (OfFn.Basic.ofFn_succ_last
              (function := fun position : Fin (length + 1) => labels position.succ)).symm).trans
            (OfFn.Basic.ofFn_succ (function := labels)).symm

end SideWord

/-- Splitting the retained intermediate word preserves the original adjacent edge occurrences. -/
private theorem outerChain_append {count : Nat} (first last middle : Fin count) :
    (before after : List (Fin count)) →
      outerChain first last (before ++ middle :: after) =
        outerChain first middle before ++ outerChain middle last after
  | [], _ => rfl
  | next :: remaining, after => congrArg (List.cons (⟨first, next⟩ : Stokes.OrientedEdge count))
      (outerChain_append next last middle remaining after)

/-- Reversing the original side reverses every actual signed edge occurrence. -/
private theorem outerChain_reverse {count : Nat} (first last : Fin count) :
    (middle : List (Fin count)) → outerChain last first middle.reverse =
      CutPath.reverse (outerChain first last middle)
  | [] => rfl
  | next :: remaining => by
      rewrite [Reverse.reverse_cons, outerChain_append, outerChain_reverse next last remaining]
      change CutPath.reverse (outerChain next last remaining) ++ [⟨next, first⟩] =
        CutPath.reverse (⟨first, next⟩ :: outerChain next last remaining)
      rewrite [RetracingWords.CutPath.reverse_cons]
      rfl

/-- The complete oriented exterior of the strip between two original side words. -/
@[expose] public def stripBoundary {count : Nat} (left right : SideWord count) :
    List (Stokes.OrientedEdge count) :=
  [⟨left.1, right.1⟩] ++ right.edges ++ [⟨right.2.1, left.2.1⟩] ++ CutPath.reverse left.edges

/-- The open outer walk traverses bottom joins, the last row and the reversed top joins. -/
@[expose] public def openRows {count : Nat} (first : SideWord count) :
    List (SideWord count) → List (Stokes.OrientedEdge count)
  | [] => first.edges
  | next :: remaining => [⟨first.1, next.1⟩] ++ openRows next remaining ++ [⟨next.2.1, first.2.1⟩]

/-- Concatenate the actual strip exteriors in their retained row order. -/
@[expose] public def stripBoundaries {count : Nat} (first : SideWord count) :
    List (SideWord count) → List (Stokes.OrientedEdge count)
  | [] => []
  | next :: remaining => stripBoundary first next ++ stripBoundaries next remaining

/-- Retain every intermediate row as the actual new internal seam word. -/
@[expose] public def rowSeams {count : Nat} (first : SideWord count) :
    List (SideWord count) → List (Stokes.OrientedEdge count)
  | [] => []
  | next :: remaining => first.edges ++ rowSeams next remaining

/-- A directed word and its reverse retain precisely its original opposite edge pairs. -/
private theorem pair_reverse {count : Nat} : (word : List (Stokes.OrientedEdge count)) →
    Stokes.EdgeReordering (word ++ CutPath.reverse word) (Stokes.pairedEdgeOccurrences word)
  | [] => .nil
  | edge :: remaining => by
      have tail := EdgeCancellation.EdgeReordering.append_right (pair_reverse remaining) [edge.reverse]
      have moved := EdgeCancellation.EdgeReordering.append_swap
        (Stokes.pairedEdgeOccurrences remaining) [edge.reverse] []
      change Stokes.EdgeReordering (edge :: (remaining ++ CutPath.reverse (edge :: remaining)))
        (edge :: edge.reverse :: Stokes.pairedEdgeOccurrences remaining)
      rewrite [RetracingWords.CutPath.reverse_cons, ← Append.append_assoc]
      exact .cons edge (tail.trans (by
        simpa only [Append.append_nil, List.cons_append, List.nil_append] using moved))

/-- Move the actual shared row pair behind the unchanged outer words. -/
private theorem move_row_pair {count : Nat} (row first last tail : List (Stokes.OrientedEdge count)) :
    Stokes.EdgeReordering (row ++ first ++ last ++ CutPath.reverse row ++ tail)
      (last ++ first ++ Stokes.pairedEdgeOccurrences row ++ tail) := by
  have left := EdgeCancellation.EdgeReordering.append_swap row (first ++ last) (CutPath.reverse row ++ tail)
  have right := EdgeCancellation.EdgeReordering.append_swap first last (row ++ CutPath.reverse row ++ tail)
  have pairs := EdgeCancellation.EdgeReordering.append_left (last ++ first)
    (EdgeCancellation.EdgeReordering.append_right (pair_reverse row) tail)
  simp only [Append.append_assoc] at left right pairs ⊢
  exact left.trans (right.trans pairs)

/-- Sew every shared row with its exact reverse while retaining the complete original outer word. -/
public theorem stripBoundaries_order {count : Nat} (first next : SideWord count) :
    (remaining : List (SideWord count)) →
      Stokes.EdgeReordering (stripBoundaries first (next :: remaining))
        ((openRows first (next :: remaining) ++ CutPath.reverse first.edges) ++
          Stokes.pairedEdgeOccurrences (rowSeams next remaining))
  | [] => by
      change Stokes.EdgeReordering
        (([⟨first.1, next.1⟩] ++ next.edges ++ [⟨next.2.1, first.2.1⟩] ++ CutPath.reverse first.edges) ++ [])
        ((([⟨first.1, next.1⟩] ++ next.edges ++ [⟨next.2.1, first.2.1⟩]) ++ CutPath.reverse first.edges) ++ [])
      simp only [Append.append_assoc, Append.append_nil]
      exact EdgeCancellation.EdgeReordering.refl _
  | last :: remaining => by
      have tail := EdgeCancellation.EdgeReordering.append_left (stripBoundary first next)
        (stripBoundaries_order next last remaining)
      let after := [⟨next.2.1, first.2.1⟩] ++ CutPath.reverse first.edges
      have moved := EdgeCancellation.EdgeReordering.append_left [⟨first.1, next.1⟩]
        (move_row_pair next.edges after (openRows next (last :: remaining))
          (Stokes.pairedEdgeOccurrences (rowSeams last remaining)))
      change Stokes.EdgeReordering (stripBoundary first next ++ stripBoundaries next (last :: remaining))
        ((([⟨first.1, next.1⟩] ++ openRows next (last :: remaining) ++ [⟨next.2.1, first.2.1⟩]) ++
          CutPath.reverse first.edges) ++
          Stokes.pairedEdgeOccurrences (next.edges ++ rowSeams last remaining))
      apply tail.trans
      dsimp only [stripBoundary]
      simpa only [Stokes.pairedEdgeOccurrences_append, after, Append.append_assoc] using moved

/-- Both opposite side words of the same quadrilateral, with their actual two-fan sewing. -/
@[expose] public def OppositeRefinement {vertexCount : Nat} (quad : IndexedQuadrilateral vertexCount)
    (outer inner : List (Fin vertexCount)) : Type :=
  (bank : Data.Vector (Stokes.OrientedTriangle vertexCount) ((outer.length + 1) + (inner.length + 1))) ×
  {patch : SewnPatch (fun index => bank index) //
    (∀ index : Fin (outer.length + 1),
      bank (index.castLE (Nat.le_add_right _ _)) = outerFaces quad.first quad.second quad.third outer index) ∧
    (∀ index : Fin (inner.length + 1),
      bank (index.natAdd (outer.length + 1)) = outerFaces quad.third quad.fourth quad.first inner index) ∧
    patch.boundary = (outerChain quad.first quad.second outer ++ [⟨quad.second, quad.third⟩]) ++
      (outerChain quad.third quad.fourth inner ++ [⟨quad.fourth, quad.first⟩]) ∧
    patch.faceIndices = List.ofFn (fun index => index)}

/-- Sew the two actual side fans without changing either retained side word.

The first fan follows the first-to-second side and the second follows the
third-to-fourth side. Their same original diagonal is sewn with opposite
orientations; unequal side lengths require no added boundary vertex.
-/
public def refineOpposite {vertexCount : Nat} (quad : IndexedQuadrilateral vertexCount)
    (outer inner : List (Fin vertexCount)) : OppositeRefinement quad outer inner := by
  let firstCount := outer.length + 1
  let lastCount := inner.length + 1
  let make : Fin (firstCount + lastCount) → Stokes.OrientedTriangle vertexCount := fun index =>
    if front : index.val < firstCount then
      outerFaces quad.first quad.second quad.third outer ⟨index.val, front⟩
    else outerFaces quad.third quad.fourth quad.first inner
      ⟨index.val - firstCount, by have bound := index.isLt; omega0⟩
  let bank := Vector.Basic.vectorOfFn make
  have firstRead (index : Fin firstCount) :
      bank (index.castLE (Nat.le_add_right firstCount lastCount)) =
        outerFaces quad.first quad.second quad.third outer index :=
    (Vector.Basic.vectorOfFn_apply make _).trans (dite_eq_left index.isLt)
  have lastRead (index : Fin lastCount) : bank (index.natAdd firstCount) =
      outerFaces quad.third quad.fourth quad.first inner index := by
    have notFront : ¬firstCount + index.val < firstCount := Nat.not_lt.mpr (Nat.le_add_right _ _)
    refine (Vector.Basic.vectorOfFn_apply make _).trans ((dite_eq_right notFront).trans ?_)
    apply congrArg (outerFaces quad.third quad.fourth quad.first inner)
    apply Fin.ext
    change firstCount + index.val - firstCount = index.val
    omega0
  let first := prepareOuterFacePatch (fun index => bank index) quad.first quad.second quad.third outer
    (fun index => index.castLE (Nat.le_add_right firstCount lastCount)) firstRead
  let last := prepareOuterFacePatch (fun index => bank index) quad.third quad.fourth quad.first inner
    (fun index => index.natAdd firstCount) lastRead
  let firstSplit := outerRadialSplit first
  let lastSplit := outerRadialSplit last
  have opposite : lastSplit.val.edge = firstSplit.val.edge.reverse :=
    lastSplit.property.1.trans (congrArg Stokes.OrientedEdge.reverse firstSplit.property.1).symm
  let patch := first.val.sew last.val firstSplit.val lastSplit.val opposite
  refine ⟨bank, patch, firstRead, lastRead, ?_, ?_⟩
  · change firstSplit.val.rest ++ lastSplit.val.rest = _
    exact congrArg₂ List.append firstSplit.property.2 lastSplit.property.2
  · change first.val.faceIndices ++ last.val.faceIndices = _
    exact (congrArg₂ List.append first.property.2.2 last.property.2.2).trans
      (OfFn.Basic.ofFn_add (function := fun index : Fin (firstCount + lastCount) => index)).symm

namespace OppositeRefinement

/-- Read the same sewn two-fan face bank as its original triangulation. -/
public def triangulation {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {outer inner : List (Fin vertexCount)} (retained : OppositeRefinement quad outer inner) :
    Stokes.Triangulation vertexCount ((outer.length + 1) + (inner.length + 1)) :=
  retained.2.val.triangulation retained.2.property.2.2.2

/-- The two-fan triangulation retains every original materialized face. -/
public theorem triangulation_faces {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {outer inner : List (Fin vertexCount)} (retained : OppositeRefinement quad outer inner)
    (index : Fin ((outer.length + 1) + (inner.length + 1))) :
    retained.triangulation.faces index = retained.1 index :=
  retained.2.val.triangulation_faces retained.2.property.2.2.2 index

/-- The two-fan triangulation retains both complete signed side words in their given order. -/
public theorem triangulation_boundary {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {outer inner : List (Fin vertexCount)} (retained : OppositeRefinement quad outer inner) :
    retained.triangulation.boundary = (outerChain quad.first quad.second outer ++ [⟨quad.second, quad.third⟩]) ++
      (outerChain quad.third quad.fourth inner ++ [⟨quad.fourth, quad.first⟩]) :=
  (retained.2.val.triangulation_boundary retained.2.property.2.2.2).trans retained.2.property.2.2.1

end OppositeRefinement

/-- The actual two-fan face count of a strip, retaining both unequal side lengths. -/
@[expose] public def stripSize {count : Nat} (left right : SideWord count) : Nat :=
  (right.2.2.length + 1) + (left.2.2.reverse.length + 1)

/-- Construct one actual strip on the two supplied original row words. -/
public def triangulateStrip {count : Nat} (left right : SideWord count) :
    {mesh : Stokes.Triangulation count (stripSize left right) // mesh.boundary = stripBoundary left right} := by
  let quad : IndexedQuadrilateral count := ⟨right.1, right.2.1, left.2.1, left.1⟩
  let retained := refineOpposite quad right.2.2 left.2.2.reverse
  let original := retained.triangulation
  let body := right.edges ++ [⟨right.2.1, left.2.1⟩] ++ CutPath.reverse left.edges
  let bottom : List (Stokes.OrientedEdge count) := [⟨left.1, right.1⟩]
  have originalBoundary : original.boundary = body ++ bottom := by
    have reading := retained.triangulation_boundary
    change original.boundary =
      (outerChain right.1 right.2.1 right.2.2 ++ [⟨right.2.1, left.2.1⟩]) ++
        (outerChain left.2.1 left.1 left.2.2.reverse ++ [⟨left.1, right.1⟩]) at reading
    rewrite [outerChain_reverse] at reading
    exact reading.trans (by
      simp only [-eq_self, -iff_self, body, bottom, SideWord.edges, Append.append_assoc]
      rfl)
  have rotated : Stokes.EdgeReordering original.boundary (stripBoundary left right) :=
    Eq.mpr (congrArg (fun word => Stokes.EdgeReordering word (stripBoundary left right)) originalBoundary)
      (by simpa only [-eq_self, -iff_self, stripBoundary, body, bottom, Append.append_assoc, Append.append_nil] using
        EdgeCancellation.EdgeReordering.append_swap body bottom [])
  let mesh := original.withBoundaryReordering (stripBoundary left right) rotated
  exact ⟨mesh, original.withBoundaryReordering_boundary (stripBoundary left right) rotated⟩

/-- A fan on a duplicate-free outer word with a disjoint apex has distinct face labels. -/
private theorem outerFaces_distinct {count : Nat} (first last inner : Fin count) :
    (middle : List (Fin count)) → (first :: (middle ++ [last])).Nodup →
      (∀ vertex ∈ first :: (middle ++ [last]), vertex ≠ inner) →
      (face : Fin (middle.length + 1)) →
      let triangle := outerFaces first last inner middle face
      triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧ triangle.third ≠ triangle.first
  | [], unique, fresh, _ =>
      ⟨(List.pairwise_cons.mp unique).1 last (.head []),
        fresh last (.tail first (.head [])), (fresh first (.head [last])).symm⟩
  | next :: remaining, unique, fresh, ⟨0, _⟩ =>
      ⟨(List.pairwise_cons.mp unique).1 next (.head (remaining ++ [last])),
        fresh next (.tail first (.head (remaining ++ [last]))),
        (fresh first (.head (next :: (remaining ++ [last])))).symm⟩
  | next :: remaining, unique, fresh, ⟨face + 1, bound⟩ =>
      outerFaces_distinct next last inner remaining (List.pairwise_cons.mp unique).2
        (fun vertex member => fresh vertex (.tail first member)) ⟨face, Nat.lt_of_succ_lt_succ bound⟩

/-- Each actual strip face has distinct labels when its two sides are duplicate-free and disjoint.

The original two-fan construction is read at its same bounded face
index. Reversing the left side preserves its distinct labels without
changing which original labels can occur on that side.
-/
public theorem triangulateStrip_distinct {count : Nat} (left right : SideWord count)
    (leftUnique : left.vertices.Nodup) (rightUnique : right.vertices.Nodup)
    (disjoint : ∀ a ∈ left.vertices, ∀ b ∈ right.vertices, a ≠ b)
    (face : Fin (stripSize left right)) :
    let triangle := (triangulateStrip left right).val.faces face
    triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧ triangle.third ≠ triangle.first := by
  let quad : IndexedQuadrilateral count := ⟨right.1, right.2.1, left.2.1, left.1⟩
  let retained := refineOpposite quad right.2.2 left.2.2.reverse
  let rightCount := right.2.2.length + 1
  let leftCount := left.2.2.reverse.length + 1
  let distinct (triangle : Stokes.OrientedTriangle count) :=
    triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧ triangle.third ≠ triangle.first
  change distinct (retained.triangulation.faces face)
  by_cases front : face.val < rightCount
  · let index : Fin rightCount := ⟨face.val, front⟩
    have same : face = index.castLE (Nat.le_add_right rightCount leftCount) := Fin.ext rfl
    have read := (retained.triangulation_faces (index.castLE (Nat.le_add_right rightCount leftCount))).trans
      (retained.2.property.1 index)
    have lastMember : left.2.1 ∈ left.vertices := by
      exact .tail left.1 (List.mem_append_right left.2.2 (.head []))
    exact Eq.mpr (congrArg distinct ((congrArg retained.triangulation.faces same).trans read))
      (outerFaces_distinct _ _ _ _ rightUnique
        (fun vertex member => (disjoint left.2.1 lastMember vertex member).symm) index)
  · have bound := face.isLt
    change face.val < rightCount + leftCount at bound
    let index : Fin leftCount := ⟨face.val - rightCount, by omega0⟩
    have same : face = index.natAdd rightCount := Fin.ext (by
      change face.val = rightCount + (face.val - rightCount)
      omega0)
    have read := (retained.triangulation_faces (index.natAdd rightCount)).trans (retained.2.property.2.1 index)
    have reversed : left.vertices.reverse = left.2.1 :: (left.2.2.reverse ++ [left.1]) := by
      change (left.1 :: (left.2.2 ++ [left.2.1])).reverse = _
      rewrite [Reverse.reverse_cons, Reverse.reverse_append]
      rfl
    have unique := Eq.mp (congrArg List.Nodup reversed) (Nodup.reverse leftUnique)
    have fresh (vertex) (member : vertex ∈ left.2.1 :: (left.2.2.reverse ++ [left.1])) : vertex ≠ right.1 :=
      disjoint vertex ((Reverse.mem_reverse _).mp
        (Eq.mpr (congrArg (fun side => vertex ∈ side) reversed) member)) right.1 (.head _)
    exact Eq.mpr (congrArg distinct ((congrArg retained.triangulation.faces same).trans read))
      (outerFaces_distinct _ _ _ _ unique fresh index)

/-- Reading the finite strip list preserves its exact adjacent-row boundary concatenation. -/
private theorem stripBoundaries_ofFn {count : Nat} (rows : Nat → SideWord count) :
    (strips : Nat) →
      (List.ofFn (fun index : Fin strips => stripBoundary (rows index.val) (rows (index.val + 1)))).flatten =
        stripBoundaries (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1)))
  | 0 => rfl
  | strips + 1 => by
      rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons, OfFn.Basic.ofFn_succ]
      change stripBoundary (rows 0) (rows 1) ++
          (List.ofFn (fun index : Fin strips =>
            stripBoundary (rows (index.val + 1)) (rows (index.val + 1 + 1)))).flatten =
        stripBoundary (rows 0) (rows 1) ++
          stripBoundaries (rows 1) (List.ofFn (fun index : Fin strips => rows (index.val + 1 + 1)))
      exact congrArg (List.append (stripBoundary (rows 0) (rows 1)))
        (stripBoundaries_ofFn (fun index => rows (index + 1)) strips)

/-- The exact intermediate row words provide every new shared strip seam. -/
private theorem rows_order {count : Nat} (rows : Nat → SideWord count)
    (strips : Nat) (positive : 0 < strips) :
    Stokes.EdgeReordering
      (stripBoundaries (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1))))
      ((openRows (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1))) ++
        CutPath.reverse (rows 0).edges) ++
        Stokes.pairedEdgeOccurrences
          (rowSeams (rows 1) (List.ofFn (fun index : Fin strips => rows (index.val + 1))).tail)) := by
  cases strips with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ strips =>
      rewrite [OfFn.Basic.ofFn_succ]
      exact stripBoundaries_order (rows 0) (rows 1)
        (List.ofFn (fun index : Fin strips => rows (index.val + 1 + 1)))

/-- Assemble and sew every unequal strip on the same original rows into one finite triangulation.

Each strip and its two fans are prepared once. Consecutive face-family
indices retain their original strip and local triangle. The complete
shared row words become actual internal edges, and the original outer
walk remains in order without vertex or edge search.
-/
public def triangulateRows {count : Nat} (rows : Nat → SideWord count) (strips : Nat) (positive : 0 < strips)
    (total : Nat) (totalRead : total = Fin.Family.total strips
      (fun index => stripSize (rows index) (rows (index + 1)))) :
    {mesh : Stokes.Triangulation count total //
      mesh.boundary = openRows (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1))) ++
        CutPath.reverse (rows 0).edges} := by
  let sizes := fun index => stripSize (rows index) (rows (index + 1))
  let cells := DependentVector.ofFn (fun index : Fin strips =>
    triangulateStrip (rows index.val) (rows (index.val + 1)))
  let family := fun index : Fin strips => (cells.get index).val
  let assembled := Stokes.Triangulation.assemble strips sizes total totalRead family
  have boundaryRead : assembled.boundary =
      stripBoundaries (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1))) :=
    (Stokes.Triangulation.assemble_boundary strips sizes total totalRead family).trans
      ((congrArg List.flatten (OfFn.Basic.ofFn_congr (fun index => (cells.get index).property))).trans
        (stripBoundaries_ofFn rows strips))
  let boundary := openRows (rows 0) (List.ofFn (fun index : Fin strips => rows (index.val + 1))) ++
    CutPath.reverse (rows 0).edges
  let seams := rowSeams (rows 1) (List.ofFn (fun index : Fin strips => rows (index.val + 1))).tail
  have ordering : Stokes.EdgeReordering assembled.boundary (boundary ++ Stokes.pairedEdgeOccurrences seams) :=
    Eq.mpr (congrArg (fun word => Stokes.EdgeReordering word
      (boundary ++ Stokes.pairedEdgeOccurrences seams)) boundaryRead) (rows_order rows strips positive)
  let mesh := assembled.withBoundarySewing boundary seams ordering
  exact ⟨mesh, assembled.withBoundarySewing_boundary boundary seams ordering⟩

/-- Consecutive positions of the original side vertex word retain their displayed directed edge. -/
private theorem outerChain_consecutive {count : Nat} (first last : Fin count) :
    (middle : List (Fin count)) → (index : Nat) →
    (bounded : index + 1 < (first :: (middle ++ [last])).length) →
    (⟨(first :: (middle ++ [last]))[index]'((Nat.lt_succ_self index).trans bounded),
      (first :: (middle ++ [last]))[index + 1]'bounded⟩ : Stokes.OrientedEdge count) ∈
        outerChain first last middle
  | [], 0, _ => List.Mem.head []
  | [], index + 1, bounded => by
      change index + 1 + 1 < 2 at bounded
      omega0
  | _ :: _, 0, _ => List.Mem.head _
  | next :: remaining, index + 1, bounded =>
      List.Mem.tail _ (outerChain_consecutive next last remaining index (Nat.lt_of_succ_lt_succ bounded))

namespace SideWord

/-- Every consecutive original label pair remains an actual edge of the side constructed from that table. -/
public theorem ofFn_edge {count length : Nat} (two : 2 ≤ length) (labels : Fin length → Fin count)
    (index : Nat) (bounded : index + 1 < length) :
    (⟨labels ⟨index, (Nat.lt_succ_self index).trans bounded⟩, labels ⟨index + 1, bounded⟩⟩ :
      Stokes.OrientedEdge count) ∈ (ofFn two labels).edges := by
  let side := ofFn two labels
  have verticesRead : side.vertices = List.ofFn labels := ofFn_vertices two labels
  have lengthRead : side.vertices.length = length :=
    (congrArg List.length verticesRead).trans OfFn.Basic.length_ofFn
  have lastBound : index + 1 < side.vertices.length := bounded.trans_eq lengthRead.symm
  have firstBound : index < side.vertices.length := (Nat.lt_succ_self index).trans lastBound
  have firstRead : side.vertices[index]'firstBound =
      labels ⟨index, (Nat.lt_succ_self index).trans bounded⟩ :=
    (getElem_congr verticesRead rfl firstBound).trans
      (OfFn.Basic.getElem_ofFn labels ⟨index, (Nat.lt_succ_self index).trans bounded⟩ _)
  have lastRead : side.vertices[index + 1]'lastBound = labels ⟨index + 1, bounded⟩ :=
    (getElem_congr verticesRead rfl lastBound).trans
      (OfFn.Basic.getElem_ofFn labels ⟨index + 1, bounded⟩ _)
  have original := outerChain_consecutive side.1 side.2.1 side.2.2 index lastBound
  exact Eq.mp (congrArg (fun edge : Stokes.OrientedEdge count => edge ∈ side.edges)
    (congrArg₂ Stokes.OrientedEdge.mk firstRead lastRead)) original

end SideWord

/-- An actual directed side occurrence selects its original bounded fan face with the same two labels. -/
private theorem outerFaces_of_edge {count : Nat} (first last inner : Fin count) :
    (middle : List (Fin count)) → (edge : Stokes.OrientedEdge count) →
    edge ∈ outerChain first last middle →
    ∃ index : Fin (middle.length + 1), outerFaces first last inner middle index =
      ⟨edge.start, edge.finish, inner⟩
  | [], edge, member => by
      have same := Membership.mem_singleton.mp member
      cases same
      exact ⟨0, rfl⟩
  | next :: remaining, edge, member => by
      rcases Membership.mem_cons.mp member with same | later
      · cases same
        exact ⟨0, rfl⟩
      · obtain ⟨index, read⟩ := outerFaces_of_edge next last inner remaining edge later
        exact ⟨index.succ, read⟩

/-- An original right-side edge selects a retained face of the actual strip triangulation. -/
public theorem triangulateStrip_right {count : Nat} (left right : SideWord count)
    (edge : Stokes.OrientedEdge count) (member : edge ∈ right.edges) :
    ∃ index : Fin (stripSize left right), (triangulateStrip left right).val.faces index =
      ⟨edge.start, edge.finish, left.2.1⟩ := by
  let quad : IndexedQuadrilateral count := ⟨right.1, right.2.1, left.2.1, left.1⟩
  let retained := refineOpposite quad right.2.2 left.2.2.reverse
  obtain ⟨index, read⟩ := outerFaces_of_edge right.1 right.2.1 left.2.1 right.2.2 edge member
  let actual := index.castLE (Nat.le_add_right (right.2.2.length + 1) (left.2.2.reverse.length + 1))
  have meshRead : (triangulateStrip left right).val.faces actual = retained.triangulation.faces actual := by
    rfl
  exact ⟨actual, meshRead.trans ((retained.triangulation_faces actual).trans
    ((retained.2.property.1 index).trans read))⟩

/-- An original reversed left-side edge selects a retained face of the actual strip triangulation. -/
public theorem triangulateStrip_left {count : Nat} (left right : SideWord count)
    (edge : Stokes.OrientedEdge count) (member : edge ∈ CutPath.reverse left.edges) :
    ∃ index : Fin (stripSize left right), (triangulateStrip left right).val.faces index =
      ⟨edge.start, edge.finish, right.1⟩ := by
  let quad : IndexedQuadrilateral count := ⟨right.1, right.2.1, left.2.1, left.1⟩
  let retained := refineOpposite quad right.2.2 left.2.2.reverse
  have selected : edge ∈ outerChain left.2.1 left.1 left.2.2.reverse :=
    Eq.mpr (congrArg (fun word => edge ∈ word) (outerChain_reverse left.1 left.2.1 left.2.2)) member
  obtain ⟨index, read⟩ := outerFaces_of_edge left.2.1 left.1 right.1 left.2.2.reverse edge selected
  let actual := index.natAdd (right.2.2.length + 1)
  have meshRead : (triangulateStrip left right).val.faces actual = retained.triangulation.faces actual := by
    rfl
  exact ⟨actual, meshRead.trans ((retained.triangulation_faces actual).trans
    ((retained.2.property.2.1 index).trans read))⟩

/-- Exact family encoding identifies each original strip face in the same assembled mesh.

This proposition retains the original bounded strip and local face. It
records the actual face cache; the signed boundary sewing does not alter
any of its entries.
-/
public abbrev RowFaces {count : Nat} (rows : Nat → SideWord count) (strips total : Nat)
    (totalRead : total = Fin.Family.total strips
      (fun index => stripSize (rows index) (rows (index + 1))))
    (mesh : Stokes.Triangulation count total) : Prop :=
  ∀ (strip : Fin strips) (face : Fin (stripSize (rows strip.val) (rows (strip.val + 1)))),
    mesh.faces (Fin.cast totalRead.symm (Fin.Family.encode strips
      (fun index => stripSize (rows index) (rows (index + 1))) ⟨strip, face⟩)) =
        (triangulateStrip (rows strip.val) (rows (strip.val + 1))).val.faces face

/-- The original row producer preserves every actual strip face at its exact encoded family index. -/
public theorem triangulateRows_faces {count : Nat} (rows : Nat → SideWord count)
    (strips : Nat) (positive : 0 < strips) (total : Nat)
    (totalRead : total = Fin.Family.total strips
      (fun index => stripSize (rows index) (rows (index + 1)))) :
    RowFaces rows strips total totalRead (triangulateRows rows strips positive total totalRead).val := by
  intro strip face
  let sizes := fun index => stripSize (rows index) (rows (index + 1))
  let cells := DependentVector.ofFn (fun index : Fin strips =>
    triangulateStrip (rows index.val) (rows (index.val + 1)))
  let family := fun index : Fin strips => (cells.get index).val
  change (Stokes.Triangulation.assemble strips sizes total totalRead family).faces
      (Fin.cast totalRead.symm (Fin.Family.encode strips sizes ⟨strip, face⟩)) = _
  have cellRead := DependentVector.ofFn_get
    (fun index : Fin strips => triangulateStrip (rows index.val) (rows (index.val + 1))) strip
  exact (Stokes.Triangulation.assemble_encode strips sizes total totalRead family strip face).trans
    (congrArg (fun cell : {value : Stokes.Triangulation count (sizes strip.val) //
      value.boundary = stripBoundary (rows strip.val) (rows (strip.val + 1))} => cell.val.faces face) cellRead)

namespace OuterRefinement

/-- Read the actual refined triangle bank as its original triangulation without replaying the sewing.

The retained patch's complete face-index word covers the same saved bank.
Its checked incidence supplies the exact outer boundary and all selected
radial/diagonal pairs; all executable fields reuse those actual values.
-/
public def triangulation {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {middle : List (Fin vertexCount)} (retained : OuterRefinement quad middle) :
    Stokes.Triangulation vertexCount (middle.length + 2) :=
  retained.2.val.triangulation retained.2.property.2.2.2.2

/-- The actual refined triangulation reads precisely the same saved bounded face. -/
public theorem triangulation_faces {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {middle : List (Fin vertexCount)} (retained : OuterRefinement quad middle)
    (index : Fin (middle.length + 2)) : retained.triangulation.faces index = retained.1 index :=
  retained.2.val.triangulation_faces retained.2.property.2.2.2.2 index

/-- The actual refined triangulation retains the same checked outer boundary word. -/
public theorem triangulation_boundary {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {middle : List (Fin vertexCount)} (retained : OuterRefinement quad middle) :
    retained.triangulation.boundary = retained.2.val.boundary :=
  retained.2.val.triangulation_boundary retained.2.property.2.2.2.2

/-- The actual refined triangulation retains the same selected radial and original diagonal seam cache. -/
public theorem triangulation_internalEdges {vertexCount : Nat} {quad : IndexedQuadrilateral vertexCount}
    {middle : List (Fin vertexCount)} (retained : OuterRefinement quad middle) :
    retained.triangulation.internalEdges = retained.2.val.seams :=
  retained.2.val.triangulation_internalEdges retained.2.property.2.2.2.2

end OuterRefinement

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral
