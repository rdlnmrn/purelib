module

public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Geometry.Rotations.Basic
public import Purelib.Topology.Knot.Spatial.Polygon
public import Purelib.Topology.Knot.Spatial.RationalGeometry
public import Purelib.Topology.Knot.Spatial.Moves
import Purelib.Data.List.Map
import Purelib.Data.Nat.Remainder
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Rational 3D ambient isotopy via triangular `Δ`-moves in `ℚ³`

Defines elementary rational triangular `Δ`-moves (`DeltaStep L₁ L₂`, replacing an edge `A → B`
of a polygonal component by `A → C → B` across a nondegenerate rational triangle `△ABC`
certified disjoint from all non-incident edges) and the generated exact rational 3D PL
ambient-isotopy equivalence relation `DeltaEquivalent`.

Proves:
1. `deltaStep_preserves_components` and `deltaStep_preserves_embedded` (every `Δ`-move
   preserves component count and constructive `SpatialLink.EmbeddingCertificate`).
2. `deltaStep_rotation` and `DeltaEquivalent.applyRotation` (full `SO(3, ℚ)` equivariance).
3. `deltaStep_to_localSpatialMove` (every `Δ`-move with an enclosing integer support box
   yields a `Spatial.Moves.LocalSpatialMove` and hence a `SpatialEquivalent`).
-/

namespace Purelib.Topology.Knot.Spatial.DeltaMove

open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rotations
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.RationalGeometry
open Purelib.Topology.Knot.Spatial.Moves

public section

set_option genInjectivity false

/-! ## Constructive list insertion and replacement helpers -/

/-- Insert `x` into `xs` immediately after position `k` (i.e. at index `k + 1` when `k < xs.length`). -/
@[expose] def listInsertAfter {α : Type} (k : Nat) (x : α) : List α → List α
  | [] => [x]
  | hd :: tl =>
      match k with
      | 0 => hd :: x :: tl
      | k' + 1 => hd :: listInsertAfter k' x tl

/-- Replace element at index `k` of `xs` with `x`. -/
@[expose] def listSetAt {α : Type} (k : Nat) (x : α) : List α → List α
  | [] => []
  | hd :: tl =>
      match k with
      | 0 => x :: tl
      | k' + 1 => hd :: listSetAt k' x tl

private theorem list_getElem_eq_idx {α : Type} (xs : List α) (a b : Nat) (h : a = b)
    (h1 : a < xs.length) (h2 : b < xs.length) : xs[a]'h1 = xs[b]'h2 := by
  subst h; rfl

/-- Exact length of `listInsertAfter`. -/
theorem listInsertAfter_length {α : Type} (k : Nat) (x : α) (xs : List α) :
    (listInsertAfter k x xs).length = xs.length + 1 := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih =>
      cases k with
      | zero => rfl
      | succ k' => exact congrArg Nat.succ (ih k')

/-- Exact length of `listSetAt`. -/
theorem listSetAt_length {α : Type} (k : Nat) (x : α) (xs : List α) :
    (listSetAt k x xs).length = xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih =>
      cases k with
      | zero => rfl
      | succ k' => exact congrArg Nat.succ (ih k')

/-- Indexing `listInsertAfter k x xs` at `i ≤ k` reads `xs[i]`. -/
theorem listInsertAfter_getElem_le {α : Type} :
    ∀ (k i : Nat) (x : α) (xs : List α) (_hik : i ≤ k)
      (h1 : i < (listInsertAfter k x xs).length) (h2 : i < xs.length),
      (listInsertAfter k x xs)[i]'h1 = xs[i]'h2
  | _, _, _, [], _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | 0, 0, _, _ :: _, _, _, _ => rfl
  | 0, _ + 1, _, _ :: _, hik, _, _ => False.elim (by omega0)
  | _ + 1, 0, _, _ :: _, _, _, _ => rfl
  | k + 1, i + 1, x, _ :: tl, hik, h1, h2 =>
      listInsertAfter_getElem_le k i x tl (Nat.le_of_succ_le_succ hik)
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Indexing `listInsertAfter k x xs` at `k + 1` reads `x`. -/
theorem listInsertAfter_getElem_eq {α : Type} :
    ∀ (k : Nat) (x : α) (xs : List α)
      (h1 : k + 1 < (listInsertAfter k x xs).length),
      (listInsertAfter k x xs)[k + 1]'h1 = x
  | k, x, [], h1 => False.elim (by
      have hLen : (listInsertAfter k x ([] : List α)).length = 1 := listInsertAfter_length k x []
      rw [hLen] at h1; omega0)
  | 0, _, _ :: _, _ => rfl
  | k + 1, x, _ :: tl, h1 =>
      listInsertAfter_getElem_eq k x tl (Nat.lt_of_succ_lt_succ h1)

/-- Indexing `listInsertAfter k x xs` at `i > k + 1` reads `xs[i - 1]`. -/
theorem listInsertAfter_getElem_gt {α : Type} :
    ∀ (k i : Nat) (x : α) (xs : List α) (_hik : k + 1 < i)
      (h1 : i < (listInsertAfter k x xs).length) (h2 : i - 1 < xs.length),
      (listInsertAfter k x xs)[i]'h1 = xs[i - 1]'h2
  | _, _, _, [], _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | 0, 0, _, _ :: _, hik, _, _ => False.elim (Nat.not_lt_zero _ hik)
  | 0, 1, _, _ :: _, hik, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hik))
  | 0, _ + 2, _, _ :: _, _, _, _ => rfl
  | _ + 1, 0, _, _ :: _, hik, _, _ => False.elim (Nat.not_lt_zero _ hik)
  | _ + 1, 1, _, _ :: _, hik, _, _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hik))
  | k + 1, i + 2, x, _ :: tl, hik, h1, h2 =>
      listInsertAfter_getElem_gt k (i + 1) x tl (Nat.lt_of_succ_lt_succ hik)
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Indexing `listSetAt k x xs` at `k` reads `x`. -/
theorem listSetAt_getElem_eq {α : Type} :
    ∀ (k : Nat) (x : α) (xs : List α) (h1 : k < (listSetAt k x xs).length),
      (listSetAt k x xs)[k]'h1 = x
  | k, x, [], h1 => False.elim (by rw [listSetAt_length] at h1; exact Nat.not_lt_zero k h1)
  | 0, _, _ :: _, _ => rfl
  | k + 1, x, _ :: tl, h1 => listSetAt_getElem_eq k x tl (Nat.lt_of_succ_lt_succ h1)

/-- Indexing `listSetAt k x xs` at `i ≠ k` reads `xs[i]`. -/
theorem listSetAt_getElem_ne {α : Type} :
    ∀ (k i : Nat) (x : α) (xs : List α) (_hne : i ≠ k)
      (h1 : i < (listSetAt k x xs).length) (h2 : i < xs.length),
      (listSetAt k x xs)[i]'h1 = xs[i]'h2
  | _, _, _, [], _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | 0, 0, _, _ :: _, hne, _, _ => False.elim (hne rfl)
  | 0, _ + 1, _, _ :: _, _, _, _ => rfl
  | _ + 1, 0, _, _ :: _, _, _, _ => rfl
  | k + 1, i + 1, x, _ :: tl, hne, h1, h2 =>
      listSetAt_getElem_ne k i x tl (fun h => hne (congrArg Nat.succ h))
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- `List.map` commutes with `listInsertAfter`. -/
theorem map_listInsertAfter {α β : Type} (f : α → β) :
    ∀ (k : Nat) (x : α) (xs : List α),
      (listInsertAfter k x xs).map f = listInsertAfter k (f x) (xs.map f)
  | k, _, [] => by cases k <;> rfl
  | 0, _, _ :: _ => rfl
  | k + 1, x, hd :: tl => congrArg (List.cons (f hd)) (map_listInsertAfter f k x tl)

/-- `List.map` commutes with `listSetAt`. -/
theorem map_listSetAt {α β : Type} (f : α → β) :
    ∀ (k : Nat) (x : α) (xs : List α),
      (listSetAt k x xs).map f = listSetAt k (f x) (xs.map f)
  | k, _, [] => by cases k <;> rfl
  | 0, _, _ :: _ => rfl
  | k + 1, x, hd :: tl => congrArg (List.cons (f hd)) (map_listSetAt f k x tl)

/-! ## Vertex insertion on a polygonal loop and component replacement on a spatial link -/

/-- Insert a new rational vertex `apex` immediately after vertex `idx`, replacing edge
`idx : A → B` with two edges `A → apex` and `apex → B`. -/
@[expose] def insertVertex (loop : PolygonalLoop) (idx : Fin loop.edgeCount)
    (apex : Point3) : PolygonalLoop :=
  ⟨listInsertAfter idx.val apex loop.vertices, by
    rw [listInsertAfter_length]; have := loop.lengthGeThree; omega0⟩

/-- Replace component `c` of a spatial link with `loop'`. -/
@[expose] def replaceComponent (link : SpatialLink) (c : Fin link.componentCount)
    (loop' : PolygonalLoop) : SpatialLink :=
  ⟨listSetAt c.val loop' link.components⟩

/-- Edge count increases by `1` after inserting a vertex. -/
theorem insertVertex_edgeCount (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3) :
    (insertVertex loop idx apex).edgeCount = loop.edgeCount + 1 :=
  listInsertAfter_length idx.val apex loop.vertices

/-- Component count is unchanged by `replaceComponent`. -/
theorem replaceComponent_componentCount (link : SpatialLink) (c : Fin link.componentCount)
    (loop' : PolygonalLoop) :
    (replaceComponent link c loop').componentCount = link.componentCount :=
  listSetAt_length c.val loop' link.components

/-- Reading component `c` after `replaceComponent c loop'` returns `loop'`. -/
theorem replaceComponent_at_self (link : SpatialLink) (c : Fin link.componentCount)
    (loop' : PolygonalLoop) (c' : Fin (replaceComponent link c loop').componentCount)
    (hEq : c'.val = c.val) :
    (replaceComponent link c loop').componentAt c' = loop' := by
  have hcLt : c.val < (listSetAt c.val loop' link.components).length := by
    rw [listSetAt_length]; exact c.isLt
  have h1 := list_getElem_eq_idx (listSetAt c.val loop' link.components) c'.val c.val hEq c'.isLt hcLt
  exact h1.trans (listSetAt_getElem_eq c.val loop' link.components hcLt)

/-- Reading component `c₂ ≠ c` after `replaceComponent c loop'` returns the original component. -/
theorem replaceComponent_at_other (link : SpatialLink) (c : Fin link.componentCount)
    (loop' : PolygonalLoop) (c₂ : Fin (replaceComponent link c loop').componentCount)
    (hNe : c₂.val ≠ c.val) :
    (replaceComponent link c loop').componentAt c₂ =
      link.componentAt ⟨c₂.val, (replaceComponent_componentCount link c loop') ▸ c₂.isLt⟩ :=
  listSetAt_getElem_ne c.val c₂.val loop' link.components hNe c₂.isLt _

/-! ## Edge characterization of `insertVertex` -/

/-- The edge at `idx` after `insertVertex` is `A → apex`. -/
theorem insertVertex_edge_AC (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3) :
    (insertVertex loop idx apex).edge
      ⟨idx.val, by rw [insertVertex_edgeCount]; exact Nat.lt_succ_of_lt idx.isLt⟩ =
    ⟨(loop.edge idx).start, apex⟩ := by
  have hLen := listInsertAfter_length idx.val apex loop.vertices
  have hLt1 : idx.val + 1 < (listInsertAfter idx.val apex loop.vertices).length := by
    rw [hLen]; exact Nat.succ_lt_succ idx.isLt
  have hMod : (idx.val + 1) % (listInsertAfter idx.val apex loop.vertices).length = idx.val + 1 :=
    Remainder.mod_eq_of_lt hLt1
  apply Segment3.ext
  · exact listInsertAfter_getElem_le idx.val idx.val apex loop.vertices (Nat.le_refl _) _ idx.isLt
  · exact (list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices) _ (idx.val + 1) hMod _ hLt1).trans
      (listInsertAfter_getElem_eq idx.val apex loop.vertices hLt1)

/-- The edge at `idx + 1` after `insertVertex` is `apex → B`. -/
theorem insertVertex_edge_CB (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3) :
    (insertVertex loop idx apex).edge
      ⟨idx.val + 1, by rw [insertVertex_edgeCount]; exact Nat.succ_lt_succ idx.isLt⟩ =
    ⟨apex, (loop.edge idx).finish⟩ := by
  have hLen := listInsertAfter_length idx.val apex loop.vertices
  apply Segment3.ext
  · exact listInsertAfter_getElem_eq idx.val apex loop.vertices _
  · cases decEq (idx.val + 1) loop.vertices.length with
    | isTrue hLast =>
        have hPosNew : 0 < (listInsertAfter idx.val apex loop.vertices).length := by
          rw [hLen]; omega0
        have hPosOld : 0 < loop.vertices.length := by have := loop.lengthGeThree; omega0
        have hModNew : (idx.val + 1 + 1) % (listInsertAfter idx.val apex loop.vertices).length = 0 := by
          rw [hLen, ← hLast]
          have h := Remainder.mul_add_mod (idx.val + 1 + 1) 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt (Nat.zero_lt_succ _)]
        have hModOld : (idx.val + 1) % loop.vertices.length = 0 := by
          rw [hLast]
          have h := Remainder.mul_add_mod loop.vertices.length 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt hPosOld]
        have hEqNew := list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices)
          ((idx.val + 1 + 1) % (listInsertAfter idx.val apex loop.vertices).length) 0 hModNew
          (by rw [hModNew]; exact hPosNew) hPosNew
        have hEqOld := list_getElem_eq_idx loop.vertices
          ((idx.val + 1) % loop.vertices.length) 0 hModOld
          (by rw [hModOld]; exact hPosOld) hPosOld
        exact hEqNew.trans ((listInsertAfter_getElem_le idx.val 0 apex loop.vertices
          (Nat.zero_le _) hPosNew hPosOld).trans hEqOld.symm)
    | isFalse hNotLast =>
        have hLtOld : idx.val + 1 < loop.vertices.length := by
          have := idx.isLt; change idx.val < loop.vertices.length at this; omega0
        have hLtNew : idx.val + 1 + 1 < (listInsertAfter idx.val apex loop.vertices).length := by
          rw [hLen]; omega0
        have hModNew : (idx.val + 1 + 1) % (listInsertAfter idx.val apex loop.vertices).length =
            idx.val + 1 + 1 := Remainder.mod_eq_of_lt hLtNew
        have hModOld : (idx.val + 1) % loop.vertices.length = idx.val + 1 :=
          Remainder.mod_eq_of_lt hLtOld
        have hEqNew := list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices)
          ((idx.val + 1 + 1) % (listInsertAfter idx.val apex loop.vertices).length)
          (idx.val + 1 + 1) hModNew (by rw [hModNew]; exact hLtNew) hLtNew
        have hEqOld := list_getElem_eq_idx loop.vertices
          ((idx.val + 1) % loop.vertices.length) (idx.val + 1) hModOld
          (by rw [hModOld]; exact hLtOld) hLtOld
        have hSub : idx.val + 1 + 1 - 1 = idx.val + 1 := by omega0
        have hGt := listInsertAfter_getElem_gt idx.val (idx.val + 1 + 1) apex loop.vertices
          (by omega0) hLtNew (by rw [hSub]; exact hLtOld)
        have hMid := list_getElem_eq_idx loop.vertices (idx.val + 1 + 1 - 1) (idx.val + 1) hSub
          (by rw [hSub]; exact hLtOld) hLtOld
        exact hEqNew.trans (hGt.trans (hMid.trans hEqOld.symm))

/-- Edges strictly before `idx` are unchanged by `insertVertex`. -/
theorem insertVertex_edge_lt (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Nat) (hk : k < idx.val) :
    (insertVertex loop idx apex).edge
      ⟨k, by rw [insertVertex_edgeCount]; have := idx.isLt; omega0⟩ =
    loop.edge ⟨k, by have := idx.isLt; omega0⟩ := by
  have hLen := listInsertAfter_length idx.val apex loop.vertices
  have hIdxLt : idx.val < loop.vertices.length := idx.isLt
  have hk1New : k + 1 < (listInsertAfter idx.val apex loop.vertices).length := by rw [hLen]; omega0
  have hk1Old : k + 1 < loop.vertices.length := by omega0
  have hModNew : (k + 1) % (listInsertAfter idx.val apex loop.vertices).length = k + 1 :=
    Remainder.mod_eq_of_lt hk1New
  have hModOld : (k + 1) % loop.vertices.length = k + 1 := Remainder.mod_eq_of_lt hk1Old
  apply Segment3.ext
  · exact listInsertAfter_getElem_le idx.val k apex loop.vertices (by omega0) _ _
  · have hEqNew := list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices)
      ((k + 1) % (listInsertAfter idx.val apex loop.vertices).length) (k + 1) hModNew
      (by rw [hModNew]; exact hk1New) hk1New
    have hEqOld := list_getElem_eq_idx loop.vertices ((k + 1) % loop.vertices.length) (k + 1) hModOld
      (by rw [hModOld]; exact hk1Old) hk1Old
    exact hEqNew.trans ((listInsertAfter_getElem_le idx.val (k + 1) apex loop.vertices
      (by omega0) hk1New hk1Old).trans hEqOld.symm)

/-- Edges strictly after `idx + 1` after `insertVertex` match old edges shifted by `1`. -/
theorem insertVertex_edge_gt (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Nat) (hkGt : idx.val + 1 < k) (hkLt : k < (insertVertex loop idx apex).edgeCount) :
    (insertVertex loop idx apex).edge ⟨k, hkLt⟩ =
      loop.edge ⟨k - 1, by rw [insertVertex_edgeCount] at hkLt; omega0⟩ := by
  have hLen := listInsertAfter_length idx.val apex loop.vertices
  have hkOld : k - 1 < loop.vertices.length := by
    unfold PolygonalLoop.edgeCount insertVertex at hkLt
    rw [hLen] at hkLt; omega0
  apply Segment3.ext
  · exact listInsertAfter_getElem_gt idx.val k apex loop.vertices hkGt _ hkOld
  · cases decEq (k + 1) (listInsertAfter idx.val apex loop.vertices).length with
    | isTrue hLast =>
        have hLastOld : k - 1 + 1 = loop.vertices.length := by rw [hLen] at hLast; omega0
        have hPosNew : 0 < (listInsertAfter idx.val apex loop.vertices).length := by rw [hLen]; omega0
        have hPosOld : 0 < loop.vertices.length := by have := loop.lengthGeThree; omega0
        have hModNew : (k + 1) % (listInsertAfter idx.val apex loop.vertices).length = 0 := by
          rw [hLast]
          have h := Remainder.mul_add_mod (listInsertAfter idx.val apex loop.vertices).length 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt hPosNew]
        have hModOld : (k - 1 + 1) % loop.vertices.length = 0 := by
          rw [hLastOld]
          have h := Remainder.mul_add_mod loop.vertices.length 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt hPosOld]
        have hEqNew := list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices)
          ((k + 1) % (listInsertAfter idx.val apex loop.vertices).length) 0 hModNew
          (by rw [hModNew]; exact hPosNew) hPosNew
        have hEqOld := list_getElem_eq_idx loop.vertices ((k - 1 + 1) % loop.vertices.length) 0 hModOld
          (by rw [hModOld]; exact hPosOld) hPosOld
        exact hEqNew.trans ((listInsertAfter_getElem_le idx.val 0 apex loop.vertices
          (Nat.zero_le _) hPosNew hPosOld).trans hEqOld.symm)
    | isFalse hNotLast =>
        have hk1New : k + 1 < (listInsertAfter idx.val apex loop.vertices).length := by
          unfold PolygonalLoop.edgeCount insertVertex at hkLt; omega0
        have hk1Old : k - 1 + 1 < loop.vertices.length := by rw [hLen] at hk1New; omega0
        have hModNew : (k + 1) % (listInsertAfter idx.val apex loop.vertices).length = k + 1 :=
          Remainder.mod_eq_of_lt hk1New
        have hModOld : (k - 1 + 1) % loop.vertices.length = k - 1 + 1 :=
          Remainder.mod_eq_of_lt hk1Old
        have hEqNew := list_getElem_eq_idx (listInsertAfter idx.val apex loop.vertices)
          ((k + 1) % (listInsertAfter idx.val apex loop.vertices).length) (k + 1) hModNew
          (by rw [hModNew]; exact hk1New) hk1New
        have hEqOld := list_getElem_eq_idx loop.vertices ((k - 1 + 1) % loop.vertices.length)
          (k - 1 + 1) hModOld (by rw [hModOld]; exact hk1Old) hk1Old
        have hSub : k + 1 - 1 = k - 1 + 1 := by omega0
        have hGt := listInsertAfter_getElem_gt idx.val (k + 1) apex loop.vertices
          (by omega0) hk1New (by rw [hSub]; exact hk1Old)
        have hMid := list_getElem_eq_idx loop.vertices (k + 1 - 1) (k - 1 + 1) hSub
          (by rw [hSub]; exact hk1Old) hk1Old
        exact hEqNew.trans (hGt.trans (hMid.trans hEqOld.symm))

/-! ## Elementary rational triangular `Δ`-move (`DeltaStep`) and `DeltaEquivalent` -/

/-- The triangle `△(A, B, apex)` associated to splitting edge `edgeIdx` of component `comp` at `apex`. -/
@[expose] def deltaTriangle (L : SpatialLink) (comp : Fin L.componentCount)
    (edgeIdx : Fin (L.componentAt comp).edgeCount) (apex : Point3) : Triangle3 :=
  let e := (L.componentAt comp).edge edgeIdx
  ⟨e.start, e.finish, apex⟩

set_option genInjectivity false in
/-- Disjointness and separating-plane certificates for the triangle and new edges of `DeltaStep`. -/
structure DeltaStepCertificates (source : SpatialLink) (comp : Fin source.componentCount)
    (edgeIdx : Fin (source.componentAt comp).edgeCount) (apex : Point3) where
  /-- Every nonadjacent edge on `comp` is strictly disjoint from `△(A, B, C)`. -/
  disjointSameComp :
    ∀ j : Fin (source.componentAt comp).edgeCount,
      ¬ (source.componentAt comp).Adjacent edgeIdx j →
      SegmentTriangleDisjoint ((source.componentAt comp).edge j)
        (deltaTriangle source comp edgeIdx apex)
  /-- Every edge on any other component is strictly disjoint from `△(A, B, C)`. -/
  disjointOtherComp :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      SegmentTriangleDisjoint ((source.componentAt c₂).edge j)
        (deltaTriangle source comp edgeIdx apex)
  /-- Separating plane between new edge `A → C` and every non-incident edge `j ≠ edgeIdx`
  on `comp` except the previous edge (which shares vertex `A`). -/
  sepACSameComp :
    ∀ j : Fin (source.componentAt comp).edgeCount,
      j ≠ edgeIdx → (source.componentAt comp).nextIndex j ≠ edgeIdx →
      PlaneSeparation ⟨((source.componentAt comp).edge edgeIdx).start, apex⟩
        ((source.componentAt comp).edge j)
  /-- Separating plane between new edge `C → B` and every non-incident edge `j ≠ edgeIdx`
  on `comp` except the next edge (which shares vertex `B`). -/
  sepCBSameComp :
    ∀ j : Fin (source.componentAt comp).edgeCount,
      j ≠ edgeIdx → (source.componentAt comp).nextIndex edgeIdx ≠ j →
      PlaneSeparation ⟨apex, ((source.componentAt comp).edge edgeIdx).finish⟩
        ((source.componentAt comp).edge j)
  /-- Separating plane between new edge `A → C` and every edge on any other component. -/
  sepACOtherComp :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      PlaneSeparation ⟨((source.componentAt comp).edge edgeIdx).start, apex⟩
        ((source.componentAt c₂).edge j)
  /-- Separating plane between new edge `C → B` and every edge on any other component. -/
  sepCBOtherComp :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      PlaneSeparation ⟨apex, ((source.componentAt comp).edge edgeIdx).finish⟩
        ((source.componentAt c₂).edge j)

set_option genInjectivity false in
/-- Constructive elementary rational `Δ`-move replacing edge `A → B` (`edgeIdx` on `comp`)
in `source` by the two edges `A → apex → B` in `target`, certified disjoint from all
non-incident edges and preserving `SpatialLink.EmbeddingCertificate`. -/
structure DeltaStep (source target : SpatialLink) where
  /-- Component index modified by the `Δ`-move. -/
  comp : Fin source.componentCount
  /-- Edge index `A → B` on `comp` being replaced by `A → apex → B`. -/
  edgeIdx : Fin (source.componentAt comp).edgeCount
  /-- New rational apex vertex `C ∈ ℚ³`. -/
  apex : Point3
  /-- Target link equals `source` with `apex` inserted after `edgeIdx` on `comp`. -/
  targetEq : target = replaceComponent source comp (insertVertex (source.componentAt comp) edgeIdx apex)
  /-- The rational triangle `△(A, B, C)` is nondegenerate (`Q((B - A) × (C - A)) > 0`). -/
  triangleNondeg : (deltaTriangle source comp edgeIdx apex).Nondegenerate
  /-- Certified embeddedness of the source link. -/
  sourceEmbedded : SpatialLink.EmbeddingCertificate source
  /-- Disjointness and separating-plane certificates for the triangle and new edges. -/
  certificates : DeltaStepCertificates source comp edgeIdx apex

namespace DeltaStep

/-- Every nonadjacent edge on `comp` is strictly disjoint from `△(A, B, C)`. -/
abbrev disjointSameComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ j : Fin (source.componentAt step.comp).edgeCount,
      ¬ (source.componentAt step.comp).Adjacent step.edgeIdx j →
      SegmentTriangleDisjoint ((source.componentAt step.comp).edge j)
        (deltaTriangle source step.comp step.edgeIdx step.apex) :=
  step.certificates.disjointSameComp

/-- Every edge on any other component is strictly disjoint from `△(A, B, C)`. -/
abbrev disjointOtherComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ step.comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      SegmentTriangleDisjoint ((source.componentAt c₂).edge j)
        (deltaTriangle source step.comp step.edgeIdx step.apex) :=
  step.certificates.disjointOtherComp

/-- Separating plane between new edge `A → C` and every non-incident edge on `comp`. -/
abbrev sepACSameComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ j : Fin (source.componentAt step.comp).edgeCount,
      j ≠ step.edgeIdx → (source.componentAt step.comp).nextIndex j ≠ step.edgeIdx →
      PlaneSeparation ⟨((source.componentAt step.comp).edge step.edgeIdx).start, step.apex⟩
        ((source.componentAt step.comp).edge j) :=
  step.certificates.sepACSameComp

/-- Separating plane between new edge `C → B` and every non-incident edge on `comp`. -/
abbrev sepCBSameComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ j : Fin (source.componentAt step.comp).edgeCount,
      j ≠ step.edgeIdx → (source.componentAt step.comp).nextIndex step.edgeIdx ≠ j →
      PlaneSeparation ⟨step.apex, ((source.componentAt step.comp).edge step.edgeIdx).finish⟩
        ((source.componentAt step.comp).edge j) :=
  step.certificates.sepCBSameComp

/-- Separating plane between new edge `A → C` and every edge on any other component. -/
abbrev sepACOtherComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ step.comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      PlaneSeparation ⟨((source.componentAt step.comp).edge step.edgeIdx).start, step.apex⟩
        ((source.componentAt c₂).edge j) :=
  step.certificates.sepACOtherComp

/-- Separating plane between new edge `C → B` and every edge on any other component. -/
abbrev sepCBOtherComp {source target : SpatialLink} (step : DeltaStep source target) :
    ∀ (c₂ : Fin source.componentCount), c₂ ≠ step.comp →
      ∀ j : Fin (source.componentAt c₂).edgeCount,
      PlaneSeparation ⟨step.apex, ((source.componentAt step.comp).edge step.edgeIdx).finish⟩
        ((source.componentAt c₂).edge j) :=
  step.certificates.sepCBOtherComp

end DeltaStep

/-- A nondegenerate triangle `△(a, b, c)` has all three vertices pairwise distinct:
`a ≠ c`, `c ≠ b`, and `a ≠ b`. -/
theorem triangle_nondeg_ne_edges {tri : Triangle3} (hNondeg : tri.Nondegenerate) :
    tri.a ≠ tri.c ∧ tri.c ≠ tri.b ∧ tri.a ≠ tri.b := by
  refine ⟨?_, ?_, ?_⟩
  · intro hAC
    have hZero : quadrance tri.normal = 0 := by
      unfold Triangle3.normal quadrance Point3.dot cross Point3.sub
      rw [hAC]; ring1
    unfold Triangle3.Nondegenerate at hNondeg
    rw [hZero] at hNondeg
    exact hNondeg.2 (Order.Basic.le_refl (0 : Rational))
  · intro hCB
    have hZero : quadrance tri.normal = 0 := by
      unfold Triangle3.normal quadrance Point3.dot cross Point3.sub
      rw [hCB]; ring1
    unfold Triangle3.Nondegenerate at hNondeg
    rw [hZero] at hNondeg
    exact hNondeg.2 (Order.Basic.le_refl (0 : Rational))
  · intro hAB
    have hZero : quadrance tri.normal = 0 := by
      unfold Triangle3.normal quadrance Point3.dot cross Point3.sub
      rw [hAB]; ring1
    unfold Triangle3.Nondegenerate at hNondeg
    rw [hZero] at hNondeg
    exact hNondeg.2 (Order.Basic.le_refl (0 : Rational))

private theorem dm_neg_pos {a : Rational} (h : a < 0) : (0 : Rational) < -a := by
  have h1 := Order.Arithmetic.add_lt_add_right_direct h (-a)
  have hL : a + -a = 0 := by ring1
  have hR : (0 : Rational) + -a = -a := by ring1
  rw [hL, hR] at h1; exact h1

private theorem dm_sub_pos {a b : Rational} (h : a < b) : (0 : Rational) < b - a :=
  Order.Arithmetic.sub_pos_direct h

private theorem dm_lt_trans {a b c : Rational} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨Order.Basic.le_trans _ _ _ h1.1 h2.1, fun hca => h1.2 (Order.Basic.le_trans _ _ _ h2.1 hca)⟩

private theorem dm_le_of_sub_nonneg {a b : Rational} (h : (0 : Rational) ≤ b - a) : a ≤ b :=
  Order.Arithmetic.le_of_sub_nonneg_direct h

private theorem dm_add_le_of_nonneg {a b : Rational} (hb : (0 : Rational) ≤ b) : a ≤ a + b := by
  have h1 := Order.Arithmetic.add_le_add_right_direct hb a
  have hL : (0 : Rational) + a = a := by ring1
  have hR : b + a = a + b := by ring1
  rw [hL, hR] at h1; exact h1

/-- Construct an explicit separating plane `SegmentTrianglePlaneSep seg tri` from any
`orient3`-certified disjointness `segmentTriangleDisjointByOrient seg tri = true`. -/
def planeSepOfOrient {seg : Segment3} {tri : Triangle3}
    (hCheck : segmentTriangleDisjointByOrient seg tri = true) :
    SegmentTrianglePlaneSep seg tri :=
  let oP := orient3 tri.a tri.b tri.c seg.start
  let oQ := orient3 tri.a tri.b tri.c seg.finish
  let oAB := orient3 seg.start seg.finish tri.a tri.b
  let oBC := orient3 seg.start seg.finish tri.b tri.c
  let oCA := orient3 seg.start seg.finish tri.c tri.a
  if h1 : 0 < oP ∧ 0 < oQ then
    let n := Point3.neg tri.normal
    let m := if oP ≤ oQ then oP else oQ
    { normal := n
      cut := Point3.dot n tri.a - m
      margin := m
      marginPositive := by
        dsimp only [m]
        by_cases hPQ : oP ≤ oQ
        · rw [ite_eq_left hPQ]; exact h1.1
        · rw [ite_eq_right hPQ]; exact h1.2
      segStartLe := by
        have hEq : Point3.dot n seg.start = Point3.dot n tri.a - oP := by
          dsimp only [n, oP]; unfold Triangle3.normal orient3 Point3.neg Point3.dot Point3.sub cross; ring1
        rw [hEq]
        apply dm_le_of_sub_nonneg
        have hLe : m ≤ oP := by
          dsimp only [m]
          by_cases hPQ : oP ≤ oQ
          · rw [ite_eq_left hPQ]
          · rw [ite_eq_right hPQ]
            have hSub : (0 : Rational) ≤ oP - oQ := by
              cases Order.Basic.le_total oP oQ with
              | inl h => exact False.elim (hPQ h)
              | inr h =>
                  have h1' := Order.Arithmetic.add_le_add_right_direct h (-oQ)
                  have hL : oQ + -oQ = 0 := by ring1
                  have hR : oP + -oQ = oP - oQ := by ring1
                  rw [hL, hR] at h1'; exact h1'
            exact dm_le_of_sub_nonneg hSub
        have hDiff : (Point3.dot n tri.a - m) - (Point3.dot n tri.a - oP) = oP - m := by ring1
        rw [hDiff]
        have h2 := Order.Arithmetic.add_le_add_right_direct hLe (-m)
        have hL : m + -m = 0 := by ring1
        have hR : oP + -m = oP - m := by ring1
        rw [hL, hR] at h2; exact h2
      segFinishLe := by
        have hEq : Point3.dot n seg.finish = Point3.dot n tri.a - oQ := by
          dsimp only [n, oQ]; unfold Triangle3.normal orient3 Point3.neg Point3.dot Point3.sub cross; ring1
        rw [hEq]
        apply dm_le_of_sub_nonneg
        have hLe : m ≤ oQ := by
          dsimp only [m]
          by_cases hPQ : oP ≤ oQ
          · rw [ite_eq_left hPQ]; exact hPQ
          · rw [ite_eq_right hPQ]
        have hDiff : (Point3.dot n tri.a - m) - (Point3.dot n tri.a - oQ) = oQ - m := by ring1
        rw [hDiff]
        have h2 := Order.Arithmetic.add_le_add_right_direct hLe (-m)
        have hL : m + -m = 0 := by ring1
        have hR : oQ + -m = oQ - m := by ring1
        rw [hL, hR] at h2; exact h2
      triAGe := by
        have hEq : Point3.dot n tri.a - m + m = Point3.dot n tri.a := by ring1
        rw [hEq]
      triBGe := by
        have hEq : Point3.dot n tri.b = Point3.dot n tri.a - m + m := by
          dsimp only [n]; unfold Triangle3.normal Point3.neg Point3.dot Point3.sub cross; ring1
        rw [hEq]
      triCGe := by
        have hEq : Point3.dot n tri.c = Point3.dot n tri.a - m + m := by
          dsimp only [n]; unfold Triangle3.normal Point3.neg Point3.dot Point3.sub cross; ring1
        rw [hEq] }
  else if h2 : oP < 0 ∧ oQ < 0 then
    let n := tri.normal
    let m := if -oP ≤ -oQ then -oP else -oQ
    { normal := n
      cut := Point3.dot n tri.a - m
      margin := m
      marginPositive := by
        dsimp only [m]
        by_cases hPQ : -oP ≤ -oQ
        · rw [ite_eq_left hPQ]; exact dm_neg_pos h2.1
        · rw [ite_eq_right hPQ]; exact dm_neg_pos h2.2
      segStartLe := by
        have hEq : Point3.dot n seg.start = Point3.dot n tri.a + oP := by
          dsimp only [n, oP]; unfold Triangle3.normal orient3 Point3.dot Point3.sub cross; ring1
        rw [hEq]
        apply dm_le_of_sub_nonneg
        have hLe : m ≤ -oP := by
          dsimp only [m]
          by_cases hPQ : -oP ≤ -oQ
          · rw [ite_eq_left hPQ]
          · rw [ite_eq_right hPQ]
            cases Order.Basic.le_total (-oP) (-oQ) with
            | inl h => exact False.elim (hPQ h)
            | inr h => exact h
        have hDiff : (Point3.dot n tri.a - m) - (Point3.dot n tri.a + oP) = (-oP) - m := by ring1
        rw [hDiff]
        have h2' := Order.Arithmetic.add_le_add_right_direct hLe (-m)
        have hL : m + -m = 0 := by ring1
        have hR : -oP + -m = -oP - m := by ring1
        rw [hL, hR] at h2'; exact h2'
      segFinishLe := by
        have hEq : Point3.dot n seg.finish = Point3.dot n tri.a + oQ := by
          dsimp only [n, oQ]; unfold Triangle3.normal orient3 Point3.dot Point3.sub cross; ring1
        rw [hEq]
        apply dm_le_of_sub_nonneg
        have hLe : m ≤ -oQ := by
          dsimp only [m]
          by_cases hPQ : -oP ≤ -oQ
          · rw [ite_eq_left hPQ]; exact hPQ
          · rw [ite_eq_right hPQ]
        have hDiff : (Point3.dot n tri.a - m) - (Point3.dot n tri.a + oQ) = (-oQ) - m := by ring1
        rw [hDiff]
        have h2' := Order.Arithmetic.add_le_add_right_direct hLe (-m)
        have hL : m + -m = 0 := by ring1
        have hR : -oQ + -m = -oQ - m := by ring1
        rw [hL, hR] at h2'; exact h2'
      triAGe := by
        have hEq : Point3.dot n tri.a - m + m = Point3.dot n tri.a := by ring1
        rw [hEq]
      triBGe := by
        have hEq : Point3.dot n tri.b = Point3.dot n tri.a - m + m := by
          dsimp only [n]; unfold Triangle3.normal Point3.dot Point3.sub cross; ring1
        rw [hEq]
      triCGe := by
        have hEq : Point3.dot n tri.c = Point3.dot n tri.a - m + m := by
          dsimp only [n]; unfold Triangle3.normal Point3.dot Point3.sub cross; ring1
        rw [hEq] }
  else if h3 : oP < 0 ∧ 0 < oQ then
    if hBC : oBC < 0 then
      let n := cross (Point3.sub seg.finish seg.start) (Point3.sub tri.c tri.b)
      { normal := n
        cut := Point3.dot n seg.start
        margin := -oBC
        marginPositive := dm_neg_pos hBC
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + (-oBC) + (oQ - oP) := by
            dsimp only [n, oP, oQ, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h3.1 h3.2)).1
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + (-oBC) := by
            dsimp only [n, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + (-oBC) := by
            dsimp only [n, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq] }
    else if hCA : oCA < 0 then
      let n := cross (Point3.sub seg.finish seg.start) (Point3.sub tri.a tri.c)
      { normal := n
        cut := Point3.dot n seg.start
        margin := -oCA
        marginPositive := dm_neg_pos hCA
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + (-oCA) := by
            dsimp only [n, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + (-oCA) + (oQ - oP) := by
            dsimp only [n, oP, oQ, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h3.1 h3.2)).1
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + (-oCA) := by
            dsimp only [n, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq] }
    else
      let n := cross (Point3.sub seg.finish seg.start) (Point3.sub tri.b tri.a)
      { normal := n
        cut := Point3.dot n seg.start
        margin := -oAB
        marginPositive := by
          have hProp := of_decide_eq_true hCheck
          rcases hProp with h | h | ⟨_, _, hAB | hB | hC⟩ | ⟨hoP, _, _⟩
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact dm_neg_pos hAB
          · exact False.elim (hBC hB)
          · exact False.elim (hCA hC)
          · exact False.elim ((dm_lt_trans hoP h3.1).2 (Order.Basic.le_refl (0 : Rational)))
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + (-oAB) := by
            dsimp only [n, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + (-oAB) := by
            dsimp only [n, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + (-oAB) + (oQ - oP) := by
            dsimp only [n, oP, oQ, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h3.1 h3.2)).1 }
  else
    have h4 : 0 < oP ∧ oQ < 0 ∧ (0 < oAB ∨ 0 < oBC ∨ 0 < oCA) := by
      have hProp := of_decide_eq_true hCheck
      rcases hProp with h | h | ⟨hp, hq, _⟩ | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
      · exact False.elim (h3 ⟨hp, hq⟩)
      · exact h
    if hBC : 0 < oBC then
      let n := cross (Point3.sub tri.c tri.b) (Point3.sub seg.finish seg.start)
      { normal := n
        cut := Point3.dot n seg.start
        margin := oBC
        marginPositive := hBC
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + oBC + (oP - oQ) := by
            dsimp only [n, oP, oQ, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h4.2.1 h4.1)).1
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + oBC := by
            dsimp only [n, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + oBC := by
            dsimp only [n, oBC]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq] }
    else if hCA : 0 < oCA then
      let n := cross (Point3.sub tri.a tri.c) (Point3.sub seg.finish seg.start)
      { normal := n
        cut := Point3.dot n seg.start
        margin := oCA
        marginPositive := hCA
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + oCA := by
            dsimp only [n, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + oCA + (oP - oQ) := by
            dsimp only [n, oP, oQ, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h4.2.1 h4.1)).1
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + oCA := by
            dsimp only [n, oCA]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq] }
    else
      let n := cross (Point3.sub tri.b tri.a) (Point3.sub seg.finish seg.start)
      { normal := n
        cut := Point3.dot n seg.start
        margin := oAB
        marginPositive := by
          rcases h4.2.2 with hAB | hB | hC
          · exact hAB
          · exact False.elim (hBC hB)
          · exact False.elim (hCA hC)
        segStartLe := Order.Basic.le_refl _
        segFinishLe := by
          have hEq : Point3.dot n seg.finish = Point3.dot n seg.start := by
            dsimp only [n]; unfold Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triAGe := by
          have hEq : Point3.dot n tri.a = Point3.dot n seg.start + oAB := by
            dsimp only [n, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triBGe := by
          have hEq : Point3.dot n tri.b = Point3.dot n seg.start + oAB := by
            dsimp only [n, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
        triCGe := by
          have hEq : Point3.dot n tri.c = Point3.dot n seg.start + oAB + (oP - oQ) := by
            dsimp only [n, oP, oQ, oAB]; unfold orient3 Point3.dot Point3.sub cross; ring1
          rw [hEq]
          exact dm_add_le_of_nonneg (dm_sub_pos (dm_lt_trans h4.2.1 h4.1)).1 }

/-- Convert any `SegmentTriangleDisjoint seg tri` certificate (`byOrient` or `byPlane`) into
an explicit separating plane `SegmentTrianglePlaneSep seg tri`. -/
def segmentTriangleDisjointToPlaneSep {seg : Segment3} {tri : Triangle3}
    (cert : SegmentTriangleDisjoint seg tri) :
    SegmentTrianglePlaneSep seg tri :=
  match cert with
  | .byOrient h => planeSepOfOrient h
  | .byPlane p => p

/-- Extract a `PlaneSeparation ⟨tri.a, tri.c⟩ seg` from `SegmentTrianglePlaneSep seg tri`. -/
def planeSepACOfTriSep {seg : Segment3} {tri : Triangle3}
    (p : SegmentTrianglePlaneSep seg tri) :
    PlaneSeparation ⟨tri.a, tri.c⟩ seg :=
  let sep : PlaneSeparation seg ⟨tri.a, tri.c⟩ :=
    { normal := p.normal
      cut := p.cut
      margin := p.margin
      marginPositive := p.marginPositive
      firstStartLe := p.segStartLe
      firstFinishLe := p.segFinishLe
      secondStartGe := p.triAGe
      secondFinishGe := p.triCGe }
  sep.symm

/-- Extract a `PlaneSeparation ⟨tri.c, tri.b⟩ seg` from `SegmentTrianglePlaneSep seg tri`. -/
def planeSepCBOfTriSep {seg : Segment3} {tri : Triangle3}
    (p : SegmentTrianglePlaneSep seg tri) :
    PlaneSeparation ⟨tri.c, tri.b⟩ seg :=
  let sep : PlaneSeparation seg ⟨tri.c, tri.b⟩ :=
    { normal := p.normal
      cut := p.cut
      margin := p.margin
      marginPositive := p.marginPositive
      firstStartLe := p.segStartLe
      firstFinishLe := p.segFinishLe
      secondStartGe := p.triCGe
      secondFinishGe := p.triBGe }
  sep.symm

/-- Derive `PlaneSeparation ⟨tri.a, tri.c⟩ seg` directly from any `SegmentTriangleDisjoint`. -/
def planeSepACOfDisjoint {seg : Segment3} {tri : Triangle3}
    (cert : SegmentTriangleDisjoint seg tri) :
    PlaneSeparation ⟨tri.a, tri.c⟩ seg :=
  planeSepACOfTriSep (segmentTriangleDisjointToPlaneSep cert)

/-- Derive `PlaneSeparation ⟨tri.c, tri.b⟩ seg` directly from any `SegmentTriangleDisjoint`. -/
def planeSepCBOfDisjoint {seg : Segment3} {tri : Triangle3}
    (cert : SegmentTriangleDisjoint seg tri) :
    PlaneSeparation ⟨tri.c, tri.b⟩ seg :=
  planeSepCBOfTriSep (segmentTriangleDisjointToPlaneSep cert)

/-- Lean smart constructor for `DeltaStep`: derives all non-adjacent same-component and all
other-component `PlaneSeparation`s automatically from `SegmentTriangleDisjoint`, requiring
explicit plane separation ONLY for the two edges adjacent to `edgeIdx` (`nextIndex edgeIdx`
against `A → C`, and the predecessor of `edgeIdx` against `C → B`). -/
def DeltaStep.ofDisjoint {source target : SpatialLink}
    (comp : Fin source.componentCount)
    (edgeIdx : Fin (source.componentAt comp).edgeCount)
    (apex : Point3)
    (targetEq : target = replaceComponent source comp (insertVertex (source.componentAt comp) edgeIdx apex))
    (triangleNondeg : (deltaTriangle source comp edgeIdx apex).Nondegenerate)
    (sourceEmbedded : SpatialLink.EmbeddingCertificate source)
    (disjointSameComp :
      ∀ j : Fin (source.componentAt comp).edgeCount,
        ¬ (source.componentAt comp).Adjacent edgeIdx j →
        SegmentTriangleDisjoint ((source.componentAt comp).edge j)
          (deltaTriangle source comp edgeIdx apex))
    (disjointOtherComp :
      ∀ (c₂ : Fin source.componentCount), c₂ ≠ comp →
        ∀ j : Fin (source.componentAt c₂).edgeCount,
        SegmentTriangleDisjoint ((source.componentAt c₂).edge j)
          (deltaTriangle source comp edgeIdx apex))
    (sepACNext :
      PlaneSeparation ⟨((source.componentAt comp).edge edgeIdx).start, apex⟩
        ((source.componentAt comp).edge ((source.componentAt comp).nextIndex edgeIdx)))
    (sepCBPrev :
      ∀ j : Fin (source.componentAt comp).edgeCount,
        (source.componentAt comp).nextIndex j = edgeIdx →
        PlaneSeparation ⟨apex, ((source.componentAt comp).edge edgeIdx).finish⟩
          ((source.componentAt comp).edge j)) :
    DeltaStep source target where
  comp := comp
  edgeIdx := edgeIdx
  apex := apex
  targetEq := targetEq
  triangleNondeg := triangleNondeg
  sourceEmbedded := sourceEmbedded
  certificates :=
    { disjointSameComp := disjointSameComp
      disjointOtherComp := disjointOtherComp
      sepACSameComp := fun j hjNe hjNext =>
        if hEq : (source.componentAt comp).nextIndex edgeIdx = j then
          hEq ▸ sepACNext
        else
          planeSepACOfDisjoint (disjointSameComp j (fun hAdj => by
            rcases hAdj with h1 | h2 | h3
            · exact hjNe h1.symm
            · exact hEq h2
            · exact hjNext h3))
      sepCBSameComp := fun j hjNe hjNext =>
        if hPrev : (source.componentAt comp).nextIndex j = edgeIdx then
          sepCBPrev j hPrev
        else
          planeSepCBOfDisjoint (disjointSameComp j (fun hAdj => by
            rcases hAdj with h1 | h2 | h3
            · exact hjNe h1.symm
            · exact hjNext h2
            · exact hPrev h3))
      sepACOtherComp := fun c₂ hc₂ j => planeSepACOfDisjoint (disjointOtherComp c₂ hc₂ j)
      sepCBOtherComp := fun c₂ hc₂ j => planeSepCBOfDisjoint (disjointOtherComp c₂ hc₂ j) }

/-- Every `Δ`-move preserves the exact number of link components. -/
theorem deltaStep_preserves_components {L₁ L₂ : SpatialLink} (step : DeltaStep L₁ L₂) :
    L₁.componentCount = L₂.componentCount := by
  rw [step.targetEq, replaceComponent_componentCount]

private def oldEdgeIndex_of_ne {n : Nat} (idx : Fin n) (k : Fin (n + 1))
    (_hk1 : k.val ≠ idx.val) (_hk2 : k.val ≠ idx.val + 1) : Fin n :=
  if _hLt : k.val < idx.val then ⟨k.val, by have := idx.isLt; omega0⟩
  else ⟨k.val - 1, by have := k.isLt; omega0⟩

private theorem insertVertex_edge_old (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Fin (insertVertex loop idx apex).edgeCount)
    (hk1 : k.val ≠ idx.val) (hk2 : k.val ≠ idx.val + 1) :
    (insertVertex loop idx apex).edge k =
      loop.edge (oldEdgeIndex_of_ne idx ⟨k.val, (insertVertex_edgeCount loop idx apex) ▸ k.isLt⟩ hk1 hk2) := by
  unfold oldEdgeIndex_of_ne
  cases Nat.decLt k.val idx.val with
  | isTrue hLt =>
      rw [dite_eq_left hLt]
      exact insertVertex_edge_lt loop idx apex k.val hLt
  | isFalse hGe =>
      rw [dite_eq_right hGe]
      exact insertVertex_edge_gt loop idx apex k.val (by omega0) k.isLt

private theorem nat_mod_succ_eq_zero {m n : Nat} (h : m + 1 = n) (hn : 0 < n) :
    (m + 1) % n = 0 := by
  rw [h]
  have hr := Remainder.mul_add_mod n 1 0
  rw [Nat.mul_one, Nat.add_zero] at hr
  rw [hr, Remainder.mod_eq_of_lt hn]

private theorem nat_mod_succ_eq_self {m n : Nat} (hm : m < n) (hne : m + 1 ≠ n) :
    (m + 1) % n = m + 1 :=
  Remainder.mod_eq_of_lt (by omega0)

private theorem nat_contra_lt_ge_succ {a b idx : Nat}
    (haLt : a < idx) (hbGe : ¬ b < idx) (hb1 : b ≠ idx) (hb2 : b ≠ idx + 1)
    (h : a + 1 = b - 1) : False := by omega0

private theorem nat_contra_ge_lt_eq {a b idx : Nat}
    (haGe : ¬ a < idx) (_ha1 : a ≠ idx) (_ha2 : a ≠ idx + 1) (hbLt : b < idx)
    (h : a - 1 + 1 = b) : False := by omega0

private theorem nat_contra_ge_ge_zero {b idx : Nat}
    (hbGe : ¬ b < idx) (hb1 : b ≠ idx) (hb2 : b ≠ idx + 1) (h : 0 = b - 1) : False := by omega0

private theorem nat_eq_of_sub_one_eq {a b idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (ha2 : a ≠ idx + 1)
    (_hbGe : ¬ b < idx) (hb1 : b ≠ idx) (hb2 : b ≠ idx + 1)
    (h : a - 1 + 1 = b - 1) : a + 1 = b := by omega0

private theorem nat_eq_of_sub_eq {a b idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (hbGe : ¬ b < idx) (hb1 : b ≠ idx)
    (h : a - 1 = b - 1) : a = b := by omega0

private theorem nat_contra_lt_ge_eq {a b idx : Nat}
    (haLt : a < idx) (hbGe : ¬ b < idx) (hb1 : b ≠ idx) (h : a = b - 1) : False := by omega0

private theorem nat_contra_ge_lt_sub {a b idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (hbLt : b < idx) (h : a - 1 = b) : False := by omega0

private theorem nat_succ_eq_succ_of_sub {a n idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (h : a - 1 + 1 = n) : a + 1 = n + 1 := by omega0

private theorem nat_succ_ne_succ_of_sub {a n idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (h : a - 1 + 1 ≠ n) : a + 1 ≠ n + 1 := by omega0

private theorem nat_sub_lt_of_lt_succ {a n idx : Nat}
    (haGe : ¬ a < idx) (ha1 : a ≠ idx) (haLt : a < n + 1) : a - 1 < n := by omega0

private theorem nonAdj_implies_old_nonAdj (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (i j : Fin (insertVertex loop idx apex).edgeCount)
    (hi1 : i.val ≠ idx.val) (hi2 : i.val ≠ idx.val + 1)
    (hj1 : j.val ≠ idx.val) (hj2 : j.val ≠ idx.val + 1)
    (hNonAdj : ¬ (insertVertex loop idx apex).Adjacent i j) :
    ¬ loop.Adjacent
        (oldEdgeIndex_of_ne idx ⟨i.val, (insertVertex_edgeCount loop idx apex) ▸ i.isLt⟩ hi1 hi2)
        (oldEdgeIndex_of_ne idx ⟨j.val, (insertVertex_edgeCount loop idx apex) ▸ j.isLt⟩ hj1 hj2) := by
  have hLen := insertVertex_edgeCount loop idx apex
  have hNPos : 0 < loop.edgeCount := Nat.lt_of_lt_of_le (by decide) loop.lengthGeThree
  have hStepNext : ∀ (a b : Fin (insertVertex loop idx apex).edgeCount)
      (ha1 : a.val ≠ idx.val) (ha2 : a.val ≠ idx.val + 1)
      (hb1 : b.val ≠ idx.val) (hb2 : b.val ≠ idx.val + 1),
      loop.nextIndex (oldEdgeIndex_of_ne idx ⟨a.val, hLen ▸ a.isLt⟩ ha1 ha2) =
        oldEdgeIndex_of_ne idx ⟨b.val, hLen ▸ b.isLt⟩ hb1 hb2 →
      (insertVertex loop idx apex).nextIndex a = b := by
    intro a b ha1 ha2 hb1 hb2 hNext
    have hv : ((oldEdgeIndex_of_ne idx ⟨a.val, hLen ▸ a.isLt⟩ ha1 ha2).val + 1) % loop.edgeCount =
        (oldEdgeIndex_of_ne idx ⟨b.val, hLen ▸ b.isLt⟩ hb1 hb2).val := congrArg Fin.val hNext
    apply Fin.ext
    change (a.val + 1) % (insertVertex loop idx apex).edgeCount = b.val
    have hModStep := congrArg (fun m => (a.val + 1) % m) hLen
    have haLtNew : a.val < loop.edgeCount + 1 := hLen ▸ a.isLt
    unfold oldEdgeIndex_of_ne at hv
    have hIdxLt : idx.val < loop.edgeCount := idx.isLt
    cases Nat.decLt a.val idx.val with
    | isTrue haLt =>
        rw [dite_eq_left haLt] at hv
        have haLtN : a.val < loop.edgeCount := Nat.lt_trans haLt hIdxLt
        have hNotEnd : a.val + 1 ≠ loop.edgeCount := Nat.ne_of_lt (Nat.lt_of_le_of_lt haLt hIdxLt)
        rw [nat_mod_succ_eq_self haLtN hNotEnd] at hv
        cases Nat.decLt b.val idx.val with
        | isTrue hbLt =>
            rw [dite_eq_left hbLt] at hv
            have hNotEndNew : a.val + 1 ≠ loop.edgeCount + 1 :=
              Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt haLt hIdxLt))
            rw [hModStep, nat_mod_succ_eq_self haLtNew hNotEndNew]
            exact hv
        | isFalse hbGe =>
            rw [dite_eq_right hbGe] at hv
            exact False.elim (nat_contra_lt_ge_succ haLt hbGe hb1 hb2 hv)
    | isFalse haGe =>
        rw [dite_eq_right haGe] at hv
        have haSubLt : a.val - 1 < loop.edgeCount := nat_sub_lt_of_lt_succ haGe ha1 haLtNew
        cases Nat.decLt b.val idx.val with
        | isTrue hbLt =>
            rw [dite_eq_left hbLt] at hv
            cases decEq (a.val - 1 + 1) loop.edgeCount with
            | isTrue hEnd =>
                rw [nat_mod_succ_eq_zero hEnd hNPos] at hv
                have hEndA : a.val + 1 = loop.edgeCount + 1 :=
                  nat_succ_eq_succ_of_sub haGe ha1 hEnd
                rw [hModStep, nat_mod_succ_eq_zero hEndA (Nat.zero_lt_succ _), hv]
            | isFalse hNotEnd =>
                rw [nat_mod_succ_eq_self haSubLt hNotEnd] at hv
                exact False.elim (nat_contra_ge_lt_eq haGe ha1 ha2 hbLt hv)
        | isFalse hbGe =>
            rw [dite_eq_right hbGe] at hv
            cases decEq (a.val - 1 + 1) loop.edgeCount with
            | isTrue hEnd =>
                rw [nat_mod_succ_eq_zero hEnd hNPos] at hv
                exact False.elim (nat_contra_ge_ge_zero hbGe hb1 hb2 hv)
            | isFalse hNotEnd =>
                rw [nat_mod_succ_eq_self haSubLt hNotEnd] at hv
                have hNotEndA : a.val + 1 ≠ loop.edgeCount + 1 :=
                  nat_succ_ne_succ_of_sub haGe ha1 hNotEnd
                rw [hModStep, nat_mod_succ_eq_self haLtNew hNotEndA]
                exact nat_eq_of_sub_one_eq haGe ha1 ha2 hbGe hb1 hb2 hv
  intro hAdj
  apply hNonAdj
  rcases hAdj with hEq | h1 | h2
  · apply Or.inl
    have hv := congrArg Fin.val hEq
    unfold oldEdgeIndex_of_ne at hv
    cases Nat.decLt i.val idx.val with
    | isTrue hiLt =>
        rw [dite_eq_left hiLt] at hv
        cases Nat.decLt j.val idx.val with
        | isTrue hjLt => rw [dite_eq_left hjLt] at hv; exact Fin.ext hv
        | isFalse hjGe =>
            rw [dite_eq_right hjGe] at hv
            exact False.elim (nat_contra_lt_ge_eq hiLt hjGe hj1 hv)
    | isFalse hiGe =>
        rw [dite_eq_right hiGe] at hv
        cases Nat.decLt j.val idx.val with
        | isTrue hjLt =>
            rw [dite_eq_left hjLt] at hv
            exact False.elim (nat_contra_ge_lt_sub hiGe hi1 hjLt hv)
        | isFalse hjGe =>
            rw [dite_eq_right hjGe] at hv
            exact Fin.ext (nat_eq_of_sub_eq hiGe hi1 hjGe hj1 hv)
  · exact Or.inr (Or.inl (hStepNext i j hi1 hi2 hj1 hj2 h1))
  · exact Or.inr (Or.inr (hStepNext j i hj1 hj2 hi1 hi2 h2))

private theorem oldEdge_ne_idx (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Fin (insertVertex loop idx apex).edgeCount)
    (hk1 : k.val ≠ idx.val) (hk2 : k.val ≠ idx.val + 1) :
    oldEdgeIndex_of_ne idx ⟨k.val, (insertVertex_edgeCount loop idx apex) ▸ k.isLt⟩ hk1 hk2 ≠ idx := by
  intro hEq
  have hv := congrArg Fin.val hEq
  unfold oldEdgeIndex_of_ne at hv
  cases Nat.decLt k.val idx.val with
  | isTrue hLt =>
      rw [dite_eq_left hLt] at hv
      have hEqV : k.val = idx.val := hv
      omega0
  | isFalse hGe =>
      rw [dite_eq_right hGe] at hv
      have hEqV : k.val - 1 = idx.val := hv
      omega0

private theorem oldEdge_next_ne_idx (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Fin (insertVertex loop idx apex).edgeCount)
    (hk1 : k.val ≠ idx.val) (hk2 : k.val ≠ idx.val + 1)
    (hNonAdj : ¬ (insertVertex loop idx apex).Adjacent
      ⟨idx.val, by rw [insertVertex_edgeCount]; exact Nat.lt_succ_of_lt idx.isLt⟩ k) :
    loop.nextIndex
      (oldEdgeIndex_of_ne idx ⟨k.val, (insertVertex_edgeCount loop idx apex) ▸ k.isLt⟩ hk1 hk2) ≠ idx := by
  intro hEq
  apply hNonAdj
  apply Or.inr; apply Or.inr
  have hLen := insertVertex_edgeCount loop idx apex
  have hv := congrArg Fin.val hEq
  change ((oldEdgeIndex_of_ne idx ⟨k.val, hLen ▸ k.isLt⟩ hk1 hk2).val + 1) % loop.edgeCount = idx.val at hv
  apply Fin.ext
  change (k.val + 1) % (insertVertex loop idx apex).edgeCount = idx.val
  unfold oldEdgeIndex_of_ne at hv
  have hN3 : 3 ≤ loop.edgeCount := loop.lengthGeThree
  have hStepK := congrArg (fun m => (k.val + 1) % m) hLen
  cases Nat.decLt k.val idx.val with
  | isTrue hLt =>
      rw [dite_eq_left hLt] at hv
      have hModOld : (k.val + 1) % loop.edgeCount = k.val + 1 :=
        Remainder.mod_eq_of_lt (by have := idx.isLt; omega0)
      rw [hModOld] at hv
      rw [hStepK, Remainder.mod_eq_of_lt (by have := idx.isLt; omega0)]
      exact hv
  | isFalse hGe =>
      rw [dite_eq_right hGe] at hv
      have hkLt : k.val < loop.edgeCount + 1 := hLen ▸ k.isLt
      cases decEq (k.val - 1 + 1) loop.edgeCount with
      | isTrue hEnd =>
          rw [hEnd] at hv
          have hSelf : loop.edgeCount % loop.edgeCount = 0 := by
            have h := Remainder.mul_add_mod loop.edgeCount 1 0
            rw [Nat.mul_one, Nat.add_zero] at h
            rw [h, Remainder.mod_eq_of_lt (by omega0)]
          rw [hSelf] at hv
          have hEndK : k.val + 1 = loop.edgeCount + 1 := by omega0
          rw [hStepK, hEndK]
          have h := Remainder.mul_add_mod (loop.edgeCount + 1) 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt (Nat.zero_lt_succ _)]
          exact hv
      | isFalse hNotEnd =>
          have hModOld : (k.val - 1 + 1) % loop.edgeCount = k.val - 1 + 1 :=
            Remainder.mod_eq_of_lt (by omega0)
          rw [hModOld] at hv
          have hEq : k.val - 1 + 1 = idx.val := hv
          omega0

private theorem oldEdge_ne_next_idx (loop : PolygonalLoop) (idx : Fin loop.edgeCount) (apex : Point3)
    (k : Fin (insertVertex loop idx apex).edgeCount)
    (hk1 : k.val ≠ idx.val) (hk2 : k.val ≠ idx.val + 1)
    (hNonAdj : ¬ (insertVertex loop idx apex).Adjacent
      ⟨idx.val + 1, by rw [insertVertex_edgeCount]; exact Nat.succ_lt_succ idx.isLt⟩ k) :
    loop.nextIndex idx ≠
      oldEdgeIndex_of_ne idx ⟨k.val, (insertVertex_edgeCount loop idx apex) ▸ k.isLt⟩ hk1 hk2 := by
  intro hEq
  apply hNonAdj
  apply Or.inr; apply Or.inl
  have hLen := insertVertex_edgeCount loop idx apex
  have hv := congrArg Fin.val hEq
  change (idx.val + 1) % loop.edgeCount =
    (oldEdgeIndex_of_ne idx ⟨k.val, hLen ▸ k.isLt⟩ hk1 hk2).val at hv
  apply Fin.ext
  change (idx.val + 1 + 1) % (insertVertex loop idx apex).edgeCount = k.val
  unfold oldEdgeIndex_of_ne at hv
  have hN3 : 3 ≤ loop.edgeCount := loop.lengthGeThree
  have hStepI := congrArg (fun m => (idx.val + 1 + 1) % m) hLen
  cases Nat.decLt k.val idx.val with
  | isTrue hLt =>
      rw [dite_eq_left hLt] at hv
      cases decEq (idx.val + 1) loop.edgeCount with
      | isTrue hEnd =>
          rw [hEnd] at hv
          have hSelf : loop.edgeCount % loop.edgeCount = 0 := by
            have h := Remainder.mul_add_mod loop.edgeCount 1 0
            rw [Nat.mul_one, Nat.add_zero] at h
            rw [h, Remainder.mod_eq_of_lt (by omega0)]
          rw [hSelf] at hv
          rw [hStepI, hEnd]
          have h := Remainder.mul_add_mod (loop.edgeCount + 1) 1 0
          rw [Nat.mul_one, Nat.add_zero] at h
          rw [h, Remainder.mod_eq_of_lt (Nat.zero_lt_succ _)]
          exact hv
      | isFalse hNotEnd =>
          have hModOld : (idx.val + 1) % loop.edgeCount = idx.val + 1 :=
            Remainder.mod_eq_of_lt (by have := idx.isLt; omega0)
          rw [hModOld] at hv
          have hEqV : idx.val + 1 = k.val := hv
          omega0
  | isFalse hGe =>
      rw [dite_eq_right hGe] at hv
      cases decEq (idx.val + 1) loop.edgeCount with
      | isTrue hEnd =>
          rw [hEnd] at hv
          have hSelf : loop.edgeCount % loop.edgeCount = 0 := by
            have h := Remainder.mul_add_mod loop.edgeCount 1 0
            rw [Nat.mul_one, Nat.add_zero] at h
            rw [h, Remainder.mod_eq_of_lt (by omega0)]
          rw [hSelf] at hv
          have hEqV : 0 = k.val - 1 := hv
          omega0
      | isFalse hNotEnd =>
          have hModOld : (idx.val + 1) % loop.edgeCount = idx.val + 1 :=
            Remainder.mod_eq_of_lt (by have := idx.isLt; omega0)
          rw [hModOld] at hv
          rw [hStepI, Remainder.mod_eq_of_lt (by have := idx.isLt; omega0)]
          have hEqV : idx.val + 1 = k.val - 1 := hv
          omega0

private theorem loop_edge_congr {a b : PolygonalLoop} (h : a = b) (k : Nat)
    (h1 : k < a.edgeCount) (h2 : k < b.edgeCount) :
    a.edge ⟨k, h1⟩ = b.edge ⟨k, h2⟩ := by
  subst h; rfl

private theorem loop_adjacent_congr {a b : PolygonalLoop} (h : a = b) (i j : Nat)
    (hi1 : i < a.edgeCount) (hj1 : j < a.edgeCount)
    (hi2 : i < b.edgeCount) (hj2 : j < b.edgeCount)
    (hNon : ¬ a.Adjacent ⟨i, hi1⟩ ⟨j, hj1⟩) :
    ¬ b.Adjacent ⟨i, hi2⟩ ⟨j, hj2⟩ := by
  subst h; exact hNon

/-- **Embeddedness preservation under rational `Δ`-moves**: every elementary rational `Δ`-move
`DeltaStep L₁ L₂` constructs a full `SpatialLink.EmbeddingCertificate L₂`. -/
def deltaStep_preserves_embedded {L₁ L₂ : SpatialLink} (step : DeltaStep L₁ L₂) :
    SpatialLink.EmbeddingCertificate L₂ := by
  rw [step.targetEq]
  let loop := L₁.componentAt step.comp
  let loop' := insertVertex loop step.edgeIdx step.apex
  have hLenC := replaceComponent_componentCount L₁ step.comp loop'
  have hLenE := insertVertex_edgeCount loop step.edgeIdx step.apex
  have hVertNe := triangle_nondeg_ne_edges step.triangleNondeg
  refine
    { nondegenerate := fun c i => ?_
      sameComponentSeparated := fun c i j hNonAdj => ?_
      distinctComponentsSeparated := fun c₁ c₂ hDiff i j => ?_ }
  · cases decEq c.val step.comp.val with
    | isTrue hc =>
        have hAt : (replaceComponent L₁ step.comp loop').componentAt c = loop' :=
          replaceComponent_at_self L₁ step.comp loop' c hc
        have hi' : i.val < loop'.edgeCount := by rw [← hAt]; exact i.isLt
        let iL : Fin loop'.edgeCount := ⟨i.val, hi'⟩
        rw [loop_edge_congr hAt i.val i.isLt hi']
        cases decEq iL.val step.edgeIdx.val with
        | isTrue hAC =>
            have hFin : iL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ :=
              Fin.ext hAC
            rw [show (⟨i.val, hi'⟩ : Fin loop'.edgeCount) = iL from rfl, hFin, insertVertex_edge_AC]
            exact hVertNe.1
        | isFalse hNotAC =>
            cases decEq iL.val (step.edgeIdx.val + 1) with
            | isTrue hCB =>
                have hFin : iL = ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ :=
                  Fin.ext hCB
                rw [show (⟨i.val, hi'⟩ : Fin loop'.edgeCount) = iL from rfl, hFin, insertVertex_edge_CB]
                exact hVertNe.2.1
            | isFalse hNotCB =>
                rw [show (⟨i.val, hi'⟩ : Fin loop'.edgeCount) = iL from rfl,
                    insertVertex_edge_old loop step.edgeIdx step.apex iL hNotAC hNotCB]
                exact step.sourceEmbedded.nondegenerate step.comp _
    | isFalse hcNe =>
        have hAt : (replaceComponent L₁ step.comp loop').componentAt c =
            L₁.componentAt ⟨c.val, hLenC ▸ c.isLt⟩ :=
          replaceComponent_at_other L₁ step.comp loop' c hcNe
        let c0 : Fin L₁.componentCount := ⟨c.val, hLenC ▸ c.isLt⟩
        have hi0 : i.val < (L₁.componentAt c0).edgeCount := by rw [← hAt]; exact i.isLt
        rw [loop_edge_congr hAt i.val i.isLt hi0]
        exact step.sourceEmbedded.nondegenerate c0 ⟨i.val, hi0⟩
  · cases decEq c.val step.comp.val with
    | isTrue hc =>
        have hAt : (replaceComponent L₁ step.comp loop').componentAt c = loop' :=
          replaceComponent_at_self L₁ step.comp loop' c hc
        have hi' : i.val < loop'.edgeCount := by rw [← hAt]; exact i.isLt
        have hj' : j.val < loop'.edgeCount := by rw [← hAt]; exact j.isLt
        let iL : Fin loop'.edgeCount := ⟨i.val, hi'⟩
        let jL : Fin loop'.edgeCount := ⟨j.val, hj'⟩
        have hNonAdjL : ¬ loop'.Adjacent iL jL :=
          loop_adjacent_congr hAt i.val j.val i.isLt j.isLt hi' hj' hNonAdj
        rw [loop_edge_congr hAt i.val i.isLt hi', loop_edge_congr hAt j.val j.isLt hj']
        change PlaneSeparation (loop'.edge iL) (loop'.edge jL)
        have hACAdjCB : loop'.Adjacent
            ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩
            ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ := by
          apply Or.inr; apply Or.inl; apply Fin.ext
          change (step.edgeIdx.val + 1) % loop'.edgeCount = step.edgeIdx.val + 1
          rw [hLenE, Remainder.mod_eq_of_lt (Nat.succ_lt_succ step.edgeIdx.isLt)]
        cases decEq iL.val step.edgeIdx.val with
        | isTrue hiAC =>
            have hFi : iL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ :=
              Fin.ext hiAC
            rw [hFi] at hNonAdjL ⊢
            have hj1 : jL.val ≠ step.edgeIdx.val := fun h => hNonAdjL (Or.inl (Fin.ext h.symm))
            have hj2 : jL.val ≠ step.edgeIdx.val + 1 := fun h =>
              hNonAdjL (by rw [show jL = ⟨step.edgeIdx.val + 1, _⟩ from Fin.ext h]; exact hACAdjCB)
            rw [insertVertex_edge_AC, insertVertex_edge_old loop step.edgeIdx step.apex jL hj1 hj2]
            exact step.sepACSameComp _ (oldEdge_ne_idx loop step.edgeIdx step.apex jL hj1 hj2)
              (oldEdge_next_ne_idx loop step.edgeIdx step.apex jL hj1 hj2 hNonAdjL)
        | isFalse hiNotAC =>
            cases decEq iL.val (step.edgeIdx.val + 1) with
            | isTrue hiCB =>
                have hFi : iL = ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ :=
                  Fin.ext hiCB
                rw [hFi] at hNonAdjL ⊢
                have hj1 : jL.val ≠ step.edgeIdx.val := fun h =>
                  hNonAdjL (by
                    rw [show jL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ from
                      Fin.ext h]
                    rcases hACAdjCB with ha | hb | hc'
                    · exact Or.inl ha.symm
                    · exact Or.inr (Or.inr hb)
                    · exact Or.inr (Or.inl hc'))
                have hj2 : jL.val ≠ step.edgeIdx.val + 1 := fun h => hNonAdjL (Or.inl (Fin.ext h.symm))
                rw [insertVertex_edge_CB, insertVertex_edge_old loop step.edgeIdx step.apex jL hj1 hj2]
                exact step.sepCBSameComp _ (oldEdge_ne_idx loop step.edgeIdx step.apex jL hj1 hj2)
                  (oldEdge_ne_next_idx loop step.edgeIdx step.apex jL hj1 hj2 hNonAdjL)
            | isFalse hiNotCB =>
                cases decEq jL.val step.edgeIdx.val with
                | isTrue hjAC =>
                    have hFj : jL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ :=
                      Fin.ext hjAC
                    rw [hFj] at hNonAdjL ⊢
                    have hNonAdjSym : ¬ loop'.Adjacent
                        ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ iL := by
                      intro h; apply hNonAdjL
                      rcases h with ha | hb | hc'
                      · exact Or.inl ha.symm
                      · exact Or.inr (Or.inr hb)
                      · exact Or.inr (Or.inl hc')
                    rw [insertVertex_edge_AC, insertVertex_edge_old loop step.edgeIdx step.apex iL hiNotAC hiNotCB]
                    exact (step.sepACSameComp _ (oldEdge_ne_idx loop step.edgeIdx step.apex iL hiNotAC hiNotCB)
                      (oldEdge_next_ne_idx loop step.edgeIdx step.apex iL hiNotAC hiNotCB hNonAdjSym)).symm
                | isFalse hjNotAC =>
                    cases decEq jL.val (step.edgeIdx.val + 1) with
                    | isTrue hjCB =>
                        have hFj : jL = ⟨step.edgeIdx.val + 1,
                            by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ :=
                          Fin.ext hjCB
                        rw [hFj] at hNonAdjL ⊢
                        have hNonAdjSym : ¬ loop'.Adjacent
                            ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ iL := by
                          intro h; apply hNonAdjL
                          rcases h with ha | hb | hc'
                          · exact Or.inl ha.symm
                          · exact Or.inr (Or.inr hb)
                          · exact Or.inr (Or.inl hc')
                        rw [insertVertex_edge_CB, insertVertex_edge_old loop step.edgeIdx step.apex iL hiNotAC hiNotCB]
                        exact (step.sepCBSameComp _ (oldEdge_ne_idx loop step.edgeIdx step.apex iL hiNotAC hiNotCB)
                          (oldEdge_ne_next_idx loop step.edgeIdx step.apex iL hiNotAC hiNotCB hNonAdjSym)).symm
                    | isFalse hjNotCB =>
                        rw [insertVertex_edge_old loop step.edgeIdx step.apex iL hiNotAC hiNotCB,
                            insertVertex_edge_old loop step.edgeIdx step.apex jL hjNotAC hjNotCB]
                        exact step.sourceEmbedded.sameComponentSeparated step.comp _ _
                          (nonAdj_implies_old_nonAdj loop step.edgeIdx step.apex iL jL
                            hiNotAC hiNotCB hjNotAC hjNotCB hNonAdjL)
    | isFalse hcNe =>
        have hAt : (replaceComponent L₁ step.comp loop').componentAt c =
            L₁.componentAt ⟨c.val, hLenC ▸ c.isLt⟩ :=
          replaceComponent_at_other L₁ step.comp loop' c hcNe
        let c0 : Fin L₁.componentCount := ⟨c.val, hLenC ▸ c.isLt⟩
        have hi0 : i.val < (L₁.componentAt c0).edgeCount := by rw [← hAt]; exact i.isLt
        have hj0 : j.val < (L₁.componentAt c0).edgeCount := by rw [← hAt]; exact j.isLt
        have hNonAdj0 : ¬ (L₁.componentAt c0).Adjacent ⟨i.val, hi0⟩ ⟨j.val, hj0⟩ :=
          loop_adjacent_congr hAt i.val j.val i.isLt j.isLt hi0 hj0 hNonAdj
        rw [loop_edge_congr hAt i.val i.isLt hi0, loop_edge_congr hAt j.val j.isLt hj0]
        exact step.sourceEmbedded.sameComponentSeparated c0 ⟨i.val, hi0⟩ ⟨j.val, hj0⟩ hNonAdj0
  · let c₁0 : Fin L₁.componentCount := ⟨c₁.val, hLenC ▸ c₁.isLt⟩
    let c₂0 : Fin L₁.componentCount := ⟨c₂.val, hLenC ▸ c₂.isLt⟩
    have hDiff0 : c₁0 ≠ c₂0 := fun h =>
      hDiff (Fin.ext (congrArg (fun x : Fin L₁.componentCount => x.val) h))
    cases decEq c₁.val step.comp.val with
    | isTrue hc₁ =>
        have hAt1 : (replaceComponent L₁ step.comp loop').componentAt c₁ = loop' :=
          replaceComponent_at_self L₁ step.comp loop' c₁ hc₁
        have hc₂Ne : c₂.val ≠ step.comp.val := fun h => hDiff (Fin.ext (hc₁.trans h.symm))
        have hAt2 : (replaceComponent L₁ step.comp loop').componentAt c₂ = L₁.componentAt c₂0 :=
          replaceComponent_at_other L₁ step.comp loop' c₂ hc₂Ne
        have hi' : i.val < loop'.edgeCount := by rw [← hAt1]; exact i.isLt
        have hj0 : j.val < (L₁.componentAt c₂0).edgeCount := by rw [← hAt2]; exact j.isLt
        let iL : Fin loop'.edgeCount := ⟨i.val, hi'⟩
        have hc₂NeComp : c₂0 ≠ step.comp := fun h => hc₂Ne (congrArg Fin.val h)
        rw [loop_edge_congr hAt1 i.val i.isLt hi', loop_edge_congr hAt2 j.val j.isLt hj0]
        change PlaneSeparation (loop'.edge iL) ((L₁.componentAt c₂0).edge ⟨j.val, hj0⟩)
        cases decEq iL.val step.edgeIdx.val with
        | isTrue hAC =>
            have hFi : iL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ :=
              Fin.ext hAC
            rw [hFi, insertVertex_edge_AC]
            exact step.sepACOtherComp c₂0 hc₂NeComp ⟨j.val, hj0⟩
        | isFalse hNotAC =>
            cases decEq iL.val (step.edgeIdx.val + 1) with
            | isTrue hCB =>
                have hFi : iL = ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ :=
                  Fin.ext hCB
                rw [hFi, insertVertex_edge_CB]
                exact step.sepCBOtherComp c₂0 hc₂NeComp ⟨j.val, hj0⟩
            | isFalse hNotCB =>
                rw [insertVertex_edge_old loop step.edgeIdx step.apex iL hNotAC hNotCB]
                exact step.sourceEmbedded.distinctComponentsSeparated step.comp c₂0 hc₂NeComp.symm _ ⟨j.val, hj0⟩
    | isFalse hc₁Ne =>
        have hAt1 : (replaceComponent L₁ step.comp loop').componentAt c₁ = L₁.componentAt c₁0 :=
          replaceComponent_at_other L₁ step.comp loop' c₁ hc₁Ne
        have hi0 : i.val < (L₁.componentAt c₁0).edgeCount := by rw [← hAt1]; exact i.isLt
        cases decEq c₂.val step.comp.val with
        | isTrue hc₂ =>
            have hAt2 : (replaceComponent L₁ step.comp loop').componentAt c₂ = loop' :=
              replaceComponent_at_self L₁ step.comp loop' c₂ hc₂
            have hj' : j.val < loop'.edgeCount := by rw [← hAt2]; exact j.isLt
            let jL : Fin loop'.edgeCount := ⟨j.val, hj'⟩
            have hc₁NeComp : c₁0 ≠ step.comp := fun h => hc₁Ne (congrArg Fin.val h)
            rw [loop_edge_congr hAt1 i.val i.isLt hi0, loop_edge_congr hAt2 j.val j.isLt hj']
            change PlaneSeparation ((L₁.componentAt c₁0).edge ⟨i.val, hi0⟩) (loop'.edge jL)
            cases decEq jL.val step.edgeIdx.val with
            | isTrue hAC =>
                have hFj : jL = ⟨step.edgeIdx.val, by rw [hLenE]; exact Nat.lt_succ_of_lt step.edgeIdx.isLt⟩ :=
                  Fin.ext hAC
                rw [hFj, insertVertex_edge_AC]
                exact (step.sepACOtherComp c₁0 hc₁NeComp ⟨i.val, hi0⟩).symm
            | isFalse hNotAC =>
                cases decEq jL.val (step.edgeIdx.val + 1) with
                | isTrue hCB =>
                    have hFj : jL = ⟨step.edgeIdx.val + 1, by rw [hLenE]; exact Nat.succ_lt_succ step.edgeIdx.isLt⟩ :=
                      Fin.ext hCB
                    rw [hFj, insertVertex_edge_CB]
                    exact (step.sepCBOtherComp c₁0 hc₁NeComp ⟨i.val, hi0⟩).symm
                | isFalse hNotCB =>
                    rw [insertVertex_edge_old loop step.edgeIdx step.apex jL hNotAC hNotCB]
                    exact step.sourceEmbedded.distinctComponentsSeparated c₁0 step.comp hc₁NeComp ⟨i.val, hi0⟩ _
        | isFalse hc₂Ne =>
            have hAt2 : (replaceComponent L₁ step.comp loop').componentAt c₂ = L₁.componentAt c₂0 :=
              replaceComponent_at_other L₁ step.comp loop' c₂ hc₂Ne
            have hj0 : j.val < (L₁.componentAt c₂0).edgeCount := by rw [← hAt2]; exact j.isLt
            rw [loop_edge_congr hAt1 i.val i.isLt hi0, loop_edge_congr hAt2 j.val j.isLt hj0]
            exact step.sourceEmbedded.distinctComponentsSeparated c₁0 c₂0 hDiff0 ⟨i.val, hi0⟩ ⟨j.val, hj0⟩

/-! ## `SO(3, ℚ)` equivariance of `DeltaStep` and `DeltaEquivalent` -/

/-- Exact rational 3D PL ambient isotopy in `ℚ³`: reflexive–symmetric–transitive closure of
elementary rational triangular `Δ`-moves (`DeltaStep`). -/
inductive DeltaEquivalent : SpatialLink → SpatialLink → Prop
  /-- Every spatial link is `Δ`-equivalent to itself. -/
  | refl (L : SpatialLink) : DeltaEquivalent L L
  /-- Forward elementary `Δ`-move replacing `A → B` by `A → C → B`. -/
  | step {L₁ L₂ : SpatialLink} (s : DeltaStep L₁ L₂) : DeltaEquivalent L₁ L₂
  /-- Reverse a `Δ`-equivalence (enabling vertex-collapsing inverse `Δ`-moves). -/
  | symm {L₁ L₂ : SpatialLink} (h : DeltaEquivalent L₁ L₂) : DeltaEquivalent L₂ L₁
  /-- Compose two `Δ`-equivalences. -/
  | trans {L₁ L₂ L₃ : SpatialLink} (h₁ : DeltaEquivalent L₁ L₂) (h₂ : DeltaEquivalent L₂ L₃) :
      DeltaEquivalent L₁ L₃

namespace DeltaEquivalent

/-- `DeltaEquivalent` preserves the exact number of link components. -/
theorem componentCount_eq {L₁ L₂ : SpatialLink} (h : DeltaEquivalent L₁ L₂) :
    L₁.componentCount = L₂.componentCount := by
  induction h with
  | refl _ => rfl
  | step s => exact deltaStep_preserves_components s
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `DeltaEquivalent` preserves certified rational embeddedness. -/
theorem embedded_iff {L₁ L₂ : SpatialLink} (h : DeltaEquivalent L₁ L₂) :
    L₁.Embedded ↔ L₂.Embedded := by
  induction h with
  | refl _ => exact Iff.rfl
  | step s => exact ⟨fun _ => ⟨deltaStep_preserves_embedded s⟩, fun _ => ⟨s.sourceEmbedded⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end DeltaEquivalent

private theorem list_length_map_dm {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length :=
  Purelib.Data.List.Map.length_map f xs

private theorem list_getElem_map_dm {α β : Type} (f : α → β) (xs : List α) :
    ∀ (k : Nat) (h1 : k < (xs.map f).length) (h2 : k < xs.length),
      (xs.map f)[k]'h1 = f (xs[k]'h2) :=
  fun k h1 h2 => Purelib.Data.List.Map.getElem_map f xs k h2 h1

/-- Any rational rotation `R ∈ SO(3, ℚ)` transports a `DeltaStep L₁ L₂` to a certified
`DeltaStep (applyRotationLink R L₁) (applyRotationLink R L₂)`. -/
def deltaStep_rotation (R : Basic.Rotation Rational) {L₁ L₂ : SpatialLink}
    (step : DeltaStep L₁ L₂) :
    DeltaStep (applyRotationLink R L₁) (applyRotationLink R L₂) := by
  have hLenC : (applyRotationLink R L₁).componentCount = L₁.componentCount :=
    list_length_map_dm _ _
  let compR : Fin (applyRotationLink R L₁).componentCount := ⟨step.comp.val, hLenC.symm ▸ step.comp.isLt⟩
  have hCompAt : (applyRotationLink R L₁).componentAt compR =
      applyRotationLoop R (L₁.componentAt step.comp) :=
    list_getElem_map_dm (applyRotationLoop R) L₁.components step.comp.val compR.isLt step.comp.isLt
  have hLenE : ((applyRotationLink R L₁).componentAt compR).edgeCount =
      (L₁.componentAt step.comp).edgeCount := by
    rw [hCompAt]; exact list_length_map_dm _ _
  let idxR : Fin ((applyRotationLink R L₁).componentAt compR).edgeCount :=
    ⟨step.edgeIdx.val, hLenE.symm ▸ step.edgeIdx.isLt⟩
  have hEdgeEq : ∀ (c : Fin (applyRotationLink R L₁).componentCount)
      (c0 : Fin L₁.componentCount) (hc : c0.val = c.val)
      (j : Fin ((applyRotationLink R L₁).componentAt c).edgeCount)
      (j0 : Fin (L₁.componentAt c0).edgeCount) (hj : j0.val = j.val),
      ((applyRotationLink R L₁).componentAt c).edge j =
        applyRotationSegment R ((L₁.componentAt c0).edge j0) := by
    intro c c0 hc j j0 hj
    have hC : (applyRotationLink R L₁).componentAt c = applyRotationLoop R (L₁.componentAt c0) := by
      have h := list_getElem_map_dm (applyRotationLoop R) L₁.components c.val c.isLt (hc ▸ c0.isLt)
      have h0 : L₁.components[c.val]'(hc ▸ c0.isLt) = L₁.components[c0.val]'c0.isLt := by
        generalize_proofs pf; revert pf; rw [← hc]; intro; rfl
      exact h.trans (congrArg (applyRotationLoop R) h0)
    have hV : ((applyRotationLink R L₁).componentAt c).vertices =
        (L₁.componentAt c0).vertices.map (applyRotation R) := congrArg PolygonalLoop.vertices hC
    have hL : ((applyRotationLink R L₁).componentAt c).edgeCount = (L₁.componentAt c0).edgeCount := by
      unfold PolygonalLoop.edgeCount; rw [hV, list_length_map_dm]
    have hGet : ∀ (xs ys : List Point3) (hEq : xs = ys.map (applyRotation R))
        (a b : Nat) (hab : a = b) (ha : a < xs.length) (hb : b < ys.length),
        xs[a]'ha = applyRotation R (ys[b]'hb) := by
      intro xs ys hEq a b hab ha hb; subst hEq; subst hab; exact list_getElem_map_dm _ _ _ ha hb
    apply Segment3.ext
    · exact hGet _ _ hV j.val j0.val hj.symm j.isLt j0.isLt
    · have hMod : (j.val + 1) % ((applyRotationLink R L₁).componentAt c).edgeCount =
          (j0.val + 1) % (L₁.componentAt c0).edgeCount :=
        (congrArg (fun m => (j.val + 1) % m) hL).trans (by rw [hj])
      exact hGet _ _ hV _ _ hMod _ _
  have hTriEq : deltaTriangle (applyRotationLink R L₁) compR idxR (applyRotation R step.apex) =
      (deltaTriangle L₁ step.comp step.edgeIdx step.apex).applyRotation R := by
    unfold deltaTriangle Triangle3.applyRotation
    rw [hEdgeEq compR step.comp rfl idxR step.edgeIdx rfl]
    rfl
  refine
    { comp := compR
      edgeIdx := idxR
      apex := applyRotation R step.apex
      targetEq := ?_
      triangleNondeg := ?_
      sourceEmbedded := applyRotation_embedded R step.sourceEmbedded
      certificates :=
        { disjointSameComp := ?_
          disjointOtherComp := ?_
          sepACSameComp := ?_
          sepCBSameComp := ?_
          sepACOtherComp := ?_
          sepCBOtherComp := ?_ } }
  · refine (congrArg (applyRotationLink R) step.targetEq).trans ?_
    unfold applyRotationLink replaceComponent
    congr 1
    rw [map_listSetAt]
    congr 1
    unfold applyRotationLoop insertVertex
    congr 1
    have hV : ((applyRotationLink R L₁).componentAt compR).vertices =
        (L₁.componentAt step.comp).vertices.map (applyRotation R) :=
      congrArg PolygonalLoop.vertices hCompAt
    exact (map_listInsertAfter (applyRotation R) step.edgeIdx.val step.apex
      (L₁.componentAt step.comp).vertices).trans (by rw [← hV]; rfl)
  · rw [hTriEq]
    unfold Triangle3.Nondegenerate Triangle3.normal Triangle3.applyRotation deltaTriangle
    have hLag : quadrance (cross
          (Point3.sub (applyRotation R ((L₁.componentAt step.comp).edge step.edgeIdx).finish)
            (applyRotation R ((L₁.componentAt step.comp).edge step.edgeIdx).start))
          (Point3.sub (applyRotation R step.apex)
            (applyRotation R ((L₁.componentAt step.comp).edge step.edgeIdx).start))) =
        quadrance (deltaTriangle L₁ step.comp step.edgeIdx step.apex).normal := by
      rw [← applyRotation_sub, ← applyRotation_sub]
      set u := Point3.sub ((L₁.componentAt step.comp).edge step.edgeIdx).finish
        ((L₁.componentAt step.comp).edge step.edgeIdx).start
      set v := Point3.sub step.apex ((L₁.componentAt step.comp).edge step.edgeIdx).start
      have h1 := lagrange_identity (applyRotation R u) (applyRotation R v)
      have h2 := lagrange_identity u v
      rw [applyRotation_quadrance, applyRotation_quadrance, applyRotation_dot] at h1
      have hEq : Point3.dot u v * Point3.dot u v + quadrance (cross (applyRotation R u) (applyRotation R v)) =
          Point3.dot u v * Point3.dot u v + quadrance (cross u v) := h1.symm.trans h2
      have hC : quadrance (cross (applyRotation R u) (applyRotation R v)) =
          (Point3.dot u v * Point3.dot u v + quadrance (cross (applyRotation R u) (applyRotation R v))) -
            Point3.dot u v * Point3.dot u v := by ring1
      rw [hC, hEq]; unfold deltaTriangle Triangle3.normal; ring1
    rw [hLag]
    exact step.triangleNondeg
  · intro j hNonAdj
    let j0 : Fin (L₁.componentAt step.comp).edgeCount := ⟨j.val, hLenE ▸ j.isLt⟩
    have hNonAdj0 : ¬ (L₁.componentAt step.comp).Adjacent step.edgeIdx j0 := by
      intro hAdj; apply hNonAdj
      rcases hAdj with h1 | h2 | h3
      · exact Or.inl (Fin.ext (congrArg (fun x : Fin (L₁.componentAt step.comp).edgeCount => x.val) h1))
      · exact Or.inr (Or.inl (Fin.ext ((congrArg (fun m => (idxR.val + 1) % m) hLenE).trans
          (congrArg Fin.val h2))))
      · exact Or.inr (Or.inr (Fin.ext ((congrArg (fun m => (j.val + 1) % m) hLenE).trans
          (congrArg Fin.val h3))))
    rw [hTriEq, hEdgeEq compR step.comp rfl j j0 rfl]
    exact (step.disjointSameComp j0 hNonAdj0).applyRotation R
  · intro c₂ hc₂ j
    let c₂0 : Fin L₁.componentCount := ⟨c₂.val, hLenC ▸ c₂.isLt⟩
    have hc₂0 : c₂0 ≠ step.comp := fun h =>
      hc₂ (Fin.ext (congrArg (fun x : Fin L₁.componentCount => x.val) h))
    have hL2 : ((applyRotationLink R L₁).componentAt c₂).edgeCount = (L₁.componentAt c₂0).edgeCount := by
      have hC : (applyRotationLink R L₁).componentAt c₂ = applyRotationLoop R (L₁.componentAt c₂0) :=
        list_getElem_map_dm (applyRotationLoop R) L₁.components c₂.val c₂.isLt c₂0.isLt
      rw [hC]; exact list_length_map_dm _ _
    let j0 : Fin (L₁.componentAt c₂0).edgeCount := ⟨j.val, hL2 ▸ j.isLt⟩
    rw [hTriEq, hEdgeEq c₂ c₂0 rfl j j0 rfl]
    exact (step.disjointOtherComp c₂0 hc₂0 j0).applyRotation R
  · intro j hjNe hjNext
    let j0 : Fin (L₁.componentAt step.comp).edgeCount := ⟨j.val, hLenE ▸ j.isLt⟩
    have hj0Ne : j0 ≠ step.edgeIdx := fun h =>
      hjNe (Fin.ext (congrArg (fun x : Fin (L₁.componentAt step.comp).edgeCount => x.val) h))
    have hj0Next : (L₁.componentAt step.comp).nextIndex j0 ≠ step.edgeIdx := fun h =>
      hjNext (Fin.ext ((congrArg (fun m => (j.val + 1) % m) hLenE).trans (congrArg Fin.val h)))
    rw [hEdgeEq compR step.comp rfl idxR step.edgeIdx rfl, hEdgeEq compR step.comp rfl j j0 rfl]
    exact applyRotationPlaneSep R (step.sepACSameComp j0 hj0Ne hj0Next)
  · intro j hjNe hjNext
    let j0 : Fin (L₁.componentAt step.comp).edgeCount := ⟨j.val, hLenE ▸ j.isLt⟩
    have hj0Ne : j0 ≠ step.edgeIdx := fun h =>
      hjNe (Fin.ext (congrArg (fun x : Fin (L₁.componentAt step.comp).edgeCount => x.val) h))
    have hj0Next : (L₁.componentAt step.comp).nextIndex step.edgeIdx ≠ j0 := fun h =>
      hjNext (Fin.ext ((congrArg (fun m => (idxR.val + 1) % m) hLenE).trans (congrArg Fin.val h)))
    rw [hEdgeEq compR step.comp rfl idxR step.edgeIdx rfl, hEdgeEq compR step.comp rfl j j0 rfl]
    exact applyRotationPlaneSep R (step.sepCBSameComp j0 hj0Ne hj0Next)
  · intro c₂ hc₂ j
    let c₂0 : Fin L₁.componentCount := ⟨c₂.val, hLenC ▸ c₂.isLt⟩
    have hc₂0 : c₂0 ≠ step.comp := fun h =>
      hc₂ (Fin.ext (congrArg (fun x : Fin L₁.componentCount => x.val) h))
    have hL2 : ((applyRotationLink R L₁).componentAt c₂).edgeCount = (L₁.componentAt c₂0).edgeCount := by
      have hC : (applyRotationLink R L₁).componentAt c₂ = applyRotationLoop R (L₁.componentAt c₂0) :=
        list_getElem_map_dm (applyRotationLoop R) L₁.components c₂.val c₂.isLt c₂0.isLt
      rw [hC]; exact list_length_map_dm _ _
    let j0 : Fin (L₁.componentAt c₂0).edgeCount := ⟨j.val, hL2 ▸ j.isLt⟩
    rw [hEdgeEq compR step.comp rfl idxR step.edgeIdx rfl, hEdgeEq c₂ c₂0 rfl j j0 rfl]
    exact applyRotationPlaneSep R (step.sepACOtherComp c₂0 hc₂0 j0)
  · intro c₂ hc₂ j
    let c₂0 : Fin L₁.componentCount := ⟨c₂.val, hLenC ▸ c₂.isLt⟩
    have hc₂0 : c₂0 ≠ step.comp := fun h =>
      hc₂ (Fin.ext (congrArg (fun x : Fin L₁.componentCount => x.val) h))
    have hL2 : ((applyRotationLink R L₁).componentAt c₂).edgeCount = (L₁.componentAt c₂0).edgeCount := by
      have hC : (applyRotationLink R L₁).componentAt c₂ = applyRotationLoop R (L₁.componentAt c₂0) :=
        list_getElem_map_dm (applyRotationLoop R) L₁.components c₂.val c₂.isLt c₂0.isLt
      rw [hC]; exact list_length_map_dm _ _
    let j0 : Fin (L₁.componentAt c₂0).edgeCount := ⟨j.val, hL2 ▸ j.isLt⟩
    rw [hEdgeEq compR step.comp rfl idxR step.edgeIdx rfl, hEdgeEq c₂ c₂0 rfl j j0 rfl]
    exact applyRotationPlaneSep R (step.sepCBOtherComp c₂0 hc₂0 j0)

/-- Rational `SO(3, ℚ)` equivariance of `DeltaEquivalent`. -/
theorem DeltaEquivalent.applyRotation (R : Basic.Rotation Rational) {L₁ L₂ : SpatialLink}
    (h : DeltaEquivalent L₁ L₂) :
    DeltaEquivalent (applyRotationLink R L₁) (applyRotationLink R L₂) := by
  induction h with
  | refl L => exact .refl (applyRotationLink R L)
  | step s => exact .step (deltaStep_rotation R s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Rational `SO(3, ℚ)` invariance of `DeltaEquivalent` in both directions. -/
theorem DeltaEquivalent.applyRotation_iff (R : Basic.Rotation Rational) (L₁ L₂ : SpatialLink) :
    DeltaEquivalent (applyRotationLink R L₁) (applyRotationLink R L₂) ↔ DeltaEquivalent L₁ L₂ := by
  constructor
  · intro h
    have hInv := DeltaEquivalent.applyRotation (invRotation R) h
    rw [applyRotationLink_inv_left, applyRotationLink_inv_left] at hInv
    exact hInv
  · exact DeltaEquivalent.applyRotation R

/-- Every `DeltaStep L₁ L₂` yields a `Spatial.Moves.LocalSpatialMove L₁ L₂` with any enclosing
integer support box (all original vertices of `L₁` remain present in `L₂`). -/
def deltaStep_to_localSpatialMove {L₁ L₂ : SpatialLink} (step : DeltaStep L₁ L₂)
    (support : Box3) : LocalSpatialMove L₁ L₂ where
  support := support
  clearance := 1
  clearancePositive := fromInt_lt_fromInt (by omega0)
  sourceEmbedded := step.sourceEmbedded
  targetEmbedded := deltaStep_preserves_embedded step
  componentCountEq := deltaStep_preserves_components step
  exteriorUnchanged := by
    intro c i _
    have hLenC : L₂.componentCount = L₁.componentCount := (deltaStep_preserves_components step).symm
    let c' : Fin L₂.componentCount := ⟨c.val, hLenC.symm ▸ c.isLt⟩
    have hEqLoop : ∀ (a b : PolygonalLoop) (h : a = b) (k : Nat)
        (h1 : k < a.edgeCount) (h2 : k < b.edgeCount),
        a.vertexAt ⟨k, h1⟩ = b.vertexAt ⟨k, h2⟩ := by
      intro a b h k h1 h2; subst h; rfl
    have hLinkAtEq : ∀ (A B : SpatialLink) (h : A = B) (k : Nat)
        (h1 : k < A.componentCount) (h2 : k < B.componentCount),
        A.componentAt ⟨k, h1⟩ = B.componentAt ⟨k, h2⟩ := by
      intro A B h k h1 h2; subst h; rfl
    cases decEq c.val step.comp.val with
    | isTrue hc =>
        have hAt : L₂.componentAt c' =
            insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex := by
          let R := replaceComponent L₁ step.comp (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
          have h1 := hLinkAtEq L₂ R step.targetEq c'.val c'.isLt (by
            have hRC := replaceComponent_componentCount L₁ step.comp
              (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
            rw [hRC]; exact c.isLt)
          exact h1.trans (replaceComponent_at_self L₁ step.comp _ _ hc)
        have hC0 : L₁.componentAt c = L₁.componentAt step.comp := by
          have hFin : c = step.comp := Fin.ext hc; rw [hFin]
        have hiS : i.val < (L₁.componentAt step.comp).vertices.length := by
          change i.val < (L₁.componentAt step.comp).edgeCount
          rw [← hC0]; exact i.isLt
        have hLenE : (L₂.componentAt c').edgeCount = (L₁.componentAt step.comp).vertices.length + 1 := by
          rw [hAt, insertVertex_edgeCount]; rfl
        cases Nat.decLe i.val step.edgeIdx.val with
        | isTrue hLe =>
            let i' : Fin (L₂.componentAt c').edgeCount := ⟨i.val, by rw [hLenE]; omega0⟩
            refine ⟨c', i', ?_⟩
            have hStep1 := hEqLoop (L₂.componentAt c')
              (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex) hAt i.val i'.isLt
              (by rw [insertVertex_edgeCount]; change i.val < (L₁.componentAt step.comp).vertices.length + 1; omega0)
            have hStep2 := hEqLoop (L₁.componentAt c) (L₁.componentAt step.comp) hC0 i.val i.isLt hiS
            rw [hStep1, hStep2]
            exact listInsertAfter_getElem_le step.edgeIdx.val i.val step.apex _ hLe _ hiS
        | isFalse hGt =>
            let i' : Fin (L₂.componentAt c').edgeCount := ⟨i.val + 1, by rw [hLenE]; omega0⟩
            refine ⟨c', i', ?_⟩
            have hStep1 := hEqLoop (L₂.componentAt c')
              (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex) hAt (i.val + 1) i'.isLt
              (by rw [insertVertex_edgeCount]
                  change i.val + 1 < (L₁.componentAt step.comp).vertices.length + 1; omega0)
            have hStep2 := hEqLoop (L₁.componentAt c) (L₁.componentAt step.comp) hC0 i.val i.isLt hiS
            rw [hStep1, hStep2]
            have hSub : i.val + 1 - 1 = i.val := by omega0
            have hGt' := listInsertAfter_getElem_gt step.edgeIdx.val (i.val + 1) step.apex
              (L₁.componentAt step.comp).vertices (by omega0)
              (by rw [listInsertAfter_length]; omega0) (by rw [hSub]; exact hiS)
            have hEq := list_getElem_eq_idx (L₁.componentAt step.comp).vertices (i.val + 1 - 1) i.val hSub
              (by rw [hSub]; exact hiS) hiS
            exact hGt'.trans hEq
    | isFalse hcNe =>
        have hAt : L₂.componentAt c' = L₁.componentAt c := by
          let R := replaceComponent L₁ step.comp (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
          have h1 := hLinkAtEq L₂ R step.targetEq c'.val c'.isLt (by
            have hRC := replaceComponent_componentCount L₁ step.comp
              (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
            rw [hRC]; exact c.isLt)
          have h2 := replaceComponent_at_other L₁ step.comp
            (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
            ⟨c'.val, by
              have hRC := replaceComponent_componentCount L₁ step.comp
                (insertVertex (L₁.componentAt step.comp) step.edgeIdx step.apex)
              rw [hRC]; exact c.isLt⟩ hcNe
          have hFin : (⟨c'.val, _⟩ : Fin L₁.componentCount) = c := Fin.ext rfl
          exact h1.trans (h2.trans (congrArg L₁.componentAt hFin))
        let i' : Fin (L₂.componentAt c').edgeCount := ⟨i.val, by rw [hAt]; exact i.isLt⟩
        exact ⟨c', i', hEqLoop (L₂.componentAt c') (L₁.componentAt c) hAt i.val i'.isLt i.isLt⟩

/-- Every `DeltaEquivalent` lifts to `Spatial.Moves.SpatialEquivalent`. -/
theorem DeltaEquivalent.toSpatialEquivalent {L₁ L₂ : SpatialLink} (h : DeltaEquivalent L₁ L₂) :
    SpatialEquivalent L₁ L₂ := by
  induction h with
  | refl L => exact .refl L
  | step s => exact .localMove (deltaStep_to_localSpatialMove s ⟨0, 0, 0, 0, 0, 0⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

end

end Purelib.Topology.Knot.Spatial.DeltaMove
