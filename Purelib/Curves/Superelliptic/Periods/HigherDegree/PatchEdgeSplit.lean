module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.SubdividedStokes
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
import Purelib.Topology.Surface.Cut.BoundaryPairs
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences.Injectivity
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Tactic.Ring

/-! # Closed-surface decomposition of coarse triangle wedge sums into subdivided interiors and paired edge defects -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ sumFin_zero)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (dyadicEdgeWedge dyadicTriangleBoundaryWedge)
open Purelib.Topology.Polygon.Stokes
  (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint
   edge_indices_eq_of_nodup triangleEdgeOccurrences triangleWedgeArea)
open Purelib.Topology.Surface.Boundary (BoundaryContactSources)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
  (ContactBank SourceContact SourceEdge sourceContacts sourceContacts_cyclic)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.TriangleEdgeOwner (sourceEdge sourceEdge_project)
open Purelib.Topology.Surface.Sewing.VertexSewing (OrientedEdge.map)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePair ProjectedEdgePairing)

/-- Direct structural sum of a finite list of Gaussian rationals. -/
@[expose] public def gaussianListSum : List Canonical → Canonical
  | [] => 0
  | head :: tail => head + gaussianListSum tail

/-- Concatenating two Gaussian lists adds their sums. -/
public theorem gaussianListSum_append (first last : List Canonical) :
    gaussianListSum (first ++ last) = gaussianListSum first + gaussianListSum last := by
  induction first with
  | nil => change gaussianListSum last = 0 + gaussianListSum last; ring1
  | cons head tail ih =>
    change head + gaussianListSum (tail ++ last) = (head + gaussianListSum tail) + gaussianListSum last
    rw [ih]; ring1

/-- Permuting a Gaussian list preserves its sum. -/
public theorem gaussianListSum_perm {first last : List Canonical} (perm : List.Perm first last) :
    gaussianListSum first = gaussianListSum last := by
  induction perm with
  | nil => rfl
  | cons head _ ih => exact congrArg (head + ·) ih
  | swap first second tail =>
    change second + (first + gaussianListSum tail) = first + (second + gaussianListSum tail)
    ring1
  | trans _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- `sumFin` agrees with `gaussianListSum` on `List.ofFn`. -/
public theorem sumFin_eq_gaussianListSum_ofFn {count : Nat} (values : Fin count → Canonical) :
    sumFin values = gaussianListSum (List.ofFn values) := by
  induction count with
  | zero =>
    exact (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
  | succ count ih =>
    rw [sumFin_succ, OfFn.Basic.ofFn_succ]
    exact congrArg (values 0 + ·) (ih fun index => values index.succ)

/-- Direct structural sum of a finite list of rational numbers. -/
@[expose] public def ratListSum : List Rational → Rational
  | [] => 0
  | head :: tail => head + ratListSum tail

/-- Weighted Cauchy–Schwarz step: `n * normSq (a + b) ≤ (n + 1) * (n * normSq a + normSq b)`. -/
private theorem normSq_add_weighted_le (n : Rational) (a b : Canonical) :
    n * normSq (a + b) ≤ (n + 1) * (n * normSq a + normSq b) := by
  have hRe : 0 ≤ (n * a.re - b.re) ^ 2 := Arithmetic.sq_nonneg_direct _
  have hIm : 0 ≤ (n * a.im - b.im) ^ 2 := Arithmetic.sq_nonneg_direct _
  have hSum := Arithmetic.add_le_add_direct hRe hIm
  have hId : (n + 1) * (n * normSq a + normSq b) - n * normSq (a + b) =
      (n * a.re - b.re) ^ 2 + (n * a.im - b.im) ^ 2 := by
    unfold normSq
    change (n + 1) * (n * (a.re ^ 2 + a.im ^ 2) + (b.re ^ 2 + b.im ^ 2)) -
        n * ((a.re + b.re) ^ 2 + (a.im + b.im) ^ 2) = _
    ring1
  have h1 := Arithmetic.add_le_add_right_direct (hId ▸ hSum) (n * normSq (a + b))
  have hL : 0 + n * normSq (a + b) = n * normSq (a + b) := by ring1
  have hR : (n + 1) * (n * normSq a + normSq b) - n * normSq (a + b) + n * normSq (a + b) =
      (n + 1) * (n * normSq a + normSq b) := by ring1
  exact hL ▸ hR ▸ h1

/-- One Cauchy–Schwarz induction step, factored outside `let` bindings so `ring1` stays O(1). -/
private theorem normSq_add_weighted_step (n : Rational) (hn : 0 < n) (a b : Canonical) (T : Rational)
    (hB : normSq b ≤ n * T) :
    normSq (a + b) ≤ (n + 1) * (normSq a + T) := by
  have hQuad := normSq_add_weighted_le n a b
  have hIH : n * normSq a + normSq b ≤ n * (normSq a + T) :=
    (Arithmetic.add_le_add_direct (Basic.le_refl (n * normSq a)) hB).trans_eq (by ring1)
  have hNP1 : (0 : Rational) ≤ n + 1 := add_nonneg hn.le (by decide)
  have hMul := hQuad.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hIH hNP1)
  have hCancel : normSq (a + b) * n ≤ ((n + 1) * (normSq a + T)) * n :=
    (show normSq (a + b) * n = n * normSq (a + b) by ring1) ▸
      hMul.trans_eq (by ring1)
  exact Arithmetic.le_of_mul_le_mul_right_direct hCancel hn

/-- Exact Cauchy–Schwarz bound: `normSq (gaussianListSum xs) ≤ xs.length * ratListSum (xs.map normSq)`. -/
public theorem normSq_gaussianListSum_le_length_mul (items : List Canonical) :
    normSq (gaussianListSum items) ≤ (items.length : Rational) * ratListSum (items.map normSq) := by
  induction items with
  | nil =>
    change (0 : Rational) ≤ (0 : Rational) * 0
    have h0 : (0 : Rational) * 0 = 0 := by ring1
    rw [h0]
  | cons head tail ih =>
    cases tail with
    | nil =>
      change normSq (head + 0) ≤ ((1 : Nat) : Rational) * (normSq head + 0)
      have hL : head + 0 = head := by ring1
      have hR : ((1 : Nat) : Rational) * (normSq head + 0) = normSq head := by
        change (1 : Rational) * (normSq head + 0) = normSq head; ring1
      rw [hL, hR]
    | cons next rest =>
      let n : Nat := (next :: rest).length
      have hnPos : (0 : Rational) < (n : Rational) :=
        Data.Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ rest.length)
      have hDone := normSq_add_weighted_step (n : Rational) hnPos head
        (gaussianListSum (next :: rest)) (ratListSum ((next :: rest).map normSq)) ih
      have hLen : (((head :: next :: rest).length : Nat) : Rational) = (n : Rational) + 1 := by
        change (((n + 1 : Nat) : Rational)) = (n : Rational) + 1
        exact Nat.cast_succ n
      exact hDone.trans_eq (by rw [hLen]; rfl)

/-- Uniform elementwise `normSq` bound on a list sum: `normSq (gaussianListSum xs) ≤ xs.length^2 * bound`. -/
public theorem normSq_gaussianListSum_le (items : List Canonical) (bound : Rational)
    (each : ∀ x ∈ items, normSq x ≤ bound) :
    normSq (gaussianListSum items) ≤ (items.length : Rational) ^ 2 * bound := by
  have hRat : ratListSum (items.map normSq) ≤ (items.length : Rational) * bound := by
    induction items with
    | nil =>
      change (0 : Rational) ≤ (0 : Rational) * bound
      have h0 : (0 : Rational) * bound = 0 := by ring1
      rw [h0]
    | cons head tail ih =>
      have hH : normSq head ≤ bound := each head List.mem_cons_self
      have hT : ratListSum (tail.map normSq) ≤ (tail.length : Rational) * bound :=
        ih fun x hx => each x (List.mem_cons_of_mem _ hx)
      have hAdd := Arithmetic.add_le_add_direct hH hT
      have hLen : (((head :: tail).length : Nat) : Rational) = (tail.length : Rational) + 1 :=
        Nat.cast_succ tail.length
      exact hAdd.trans_eq (by rw [hLen]; ring1)
  have hLenNonneg : (0 : Rational) ≤ (items.length : Rational) :=
    Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le items.length)
  exact (normSq_gaussianListSum_le_length_mul items).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct hRat hLenNonneg).trans_eq (by ring1))

/-- Uniform elementwise `normSq` bound on a `Fin`-indexed Gaussian sum. -/
public theorem normSq_sumFin_le {count : Nat} (values : Fin count → Canonical) (bound : Rational)
    (each : ∀ index : Fin count, normSq (values index) ≤ bound) :
    normSq (sumFin values) ≤ (count : Rational) ^ 2 * bound := by
  rw [sumFin_eq_gaussianListSum_ofFn]
  have hBound := normSq_gaussianListSum_le (List.ofFn values) bound fun x hx => by
    rcases OfFn.Basic.mem_ofFn.mp hx with ⟨idx, rfl⟩
    exact each idx
  have hLen : (List.ofFn values).length = count := OfFn.Basic.length_ofFn (function := values)
  rw [hLen] at hBound
  exact hBound

section PatchSplit

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}

/-- Append two `List.Perm` witnesses cleanly. -/
private theorem perm_append {α : Type} {a b c d : List α} (p1 : List.Perm a b) (p2 : List.Perm c d) :
    List.Perm (a ++ c) (b ++ d) :=
  (Permutation.append_right c p1).trans (Permutation.append_left b p2)

/-- Swap two blocks without a trailing list. -/
private theorem perm_append_comm_local {α : Type} (first second : List α) :
    List.Perm (first ++ second) (second ++ first) := by
  have h := Permutation.append_swap first second []
  rw [Append.append_nil, Append.append_nil] at h
  exact h

/-- A `BoundarySplit` decomposes its boundary list as a permutation of `edge :: rest`. -/
private theorem boundarySplit_perm {boundary : List (OrientedEdge vertexCount)}
    (split : Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes.BoundarySplit boundary) :
    List.Perm boundary (split.edge :: split.rest) := by
  cases split with
  | mk before edge after eq =>
    cases eq
    unfold Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes.BoundarySplit.rest
    exact perm_append_comm_local before (edge :: after)

/-- Every assembly partitions the edges of its face list into its exposed boundary and its internal seam pairs. -/
private theorem assembly_edges_perm :
    {indices : List (Fin faceCount)} → {boundary : List (OrientedEdge vertexCount)} →
    {patch : CutPatch faces indices boundary} → (assembly : CutPatch.Assembly faces patch) →
    List.Perm (indices.flatMap fun i => (faces i).boundary)
      (boundary ++ (sourceContacts assembly).flatMap fun c => [c.left.project faces, c.right.project faces])
  | _, _, _, .triangle index => by
    change List.Perm ((faces index).boundary ++ []) ((faces index).boundary ++ [])
    exact Permutation.refl _
  | _, _, _, .sew (firstIndices := firstIndices) (secondIndices := secondIndices)
      left right firstBase secondBase opposite seam => by
    have ihL := assembly_edges_perm left
    have ihR := assembly_edges_perm right
    have hBoth := perm_append ihL ihR
    have hFirst := boundarySplit_perm firstBase
    have hSecond := boundarySplit_perm secondBase
    let c := SourceContact.ofSeam seam opposite
    have hLeftProj : c.left.project faces = firstBase.edge := by
      change (sourceEdge _).project faces = firstBase.edge
      rw [sourceEdge_project]
      exact seam.firstLift.edge_eq
    have hRightProj : c.right.project faces = secondBase.edge := by
      change (sourceEdge _).project faces = secondBase.edge
      rw [sourceEdge_project]
      exact seam.secondLift.edge_eq
    change List.Perm ((firstIndices ++ secondIndices).flatMap fun i => (faces i).boundary)
      ((firstBase.rest ++ secondBase.rest) ++
        ([c.left.project faces, c.right.project faces] ++
          ((sourceContacts left ++ sourceContacts right).flatMap
            fun k => [k.left.project faces, k.right.project faces])))
    rw [Flatten.flatMap_append, hLeftProj, hRightProj, Flatten.flatMap_append]
    let e1 := firstBase.edge
    let e2 := secondBase.edge
    let r1 := firstBase.rest
    let r2 := secondBase.rest
    let cL := (sourceContacts left).flatMap fun k => [k.left.project faces, k.right.project faces]
    let cR := (sourceContacts right).flatMap fun k => [k.left.project faces, k.right.project faces]
    have hStep1 : List.Perm ((_ ++ cL) ++ (_ ++ cR)) (((e1 :: r1) ++ cL) ++ ((e2 :: r2) ++ cR)) :=
      perm_append (Permutation.append_right cL hFirst) (Permutation.append_right cR hSecond)
    have hStep2 : List.Perm (((e1 :: r1) ++ cL) ++ ((e2 :: r2) ++ cR))
        (e1 :: e2 :: ((r1 ++ cL) ++ (r2 ++ cR))) := by
      change List.Perm (e1 :: ((r1 ++ cL) ++ e2 :: (r2 ++ cR)))
        (e1 :: e2 :: ((r1 ++ cL) ++ (r2 ++ cR)))
      exact List.Perm.cons e1 (Permutation.symm (Permutation.move_head e2 (r1 ++ cL) (r2 ++ cR)))
    have hStep3 : List.Perm ((r1 ++ cL) ++ (r2 ++ cR)) ((r1 ++ r2) ++ (cL ++ cR)) := by
      rw [Append.append_assoc, Append.append_assoc]
      apply Permutation.append_left r1
      rw [← Append.append_assoc cL r2 cR, ← Append.append_assoc r2 cL cR]
      exact Permutation.append_swap cL r2 cR
    have hStep4 : List.Perm (e1 :: e2 :: ((r1 ++ r2) ++ (cL ++ cR)))
        ((r1 ++ r2) ++ (e1 :: e2 :: (cL ++ cR))) := by
      have p1 := Permutation.move_head e2 (r1 ++ r2) (cL ++ cR)
      have p2 := Permutation.move_head e1 (r1 ++ r2) (e2 :: (cL ++ cR))
      exact (List.Perm.cons e1 p1).trans p2
    exact hBoth.trans (hStep1.trans (hStep2.trans ((List.Perm.cons e1 (List.Perm.cons e2 hStep3)).trans hStep4)))

/-- Map `ProjectedEdgePair.occurrences` of the pairing pairs to the projected contacts of
`BoundaryContactBank.build`. -/
private theorem exposed_occurrences_eq {indices : List (Fin faceCount)}
    {boundary : List (OrientedEdge vertexCount)} {patch : CutPatch faces indices boundary}
    (pairing : ProjectedEdgePairing patch.vertexLabels patch.boundary)
    (contacts : BoundaryContactBank patch pairing)
    (originalContacts : contacts = BoundaryContactBank.build patch pairing) :
    (ProjectedEdgePair.occurrences pairing.pairs).map (OrientedEdge.map patch.vertexLabels) =
      contacts.contacts.flatMap fun c => [c.left.project faces, c.right.project faces] := by
  rw [contacts.contacts_eq]
  have entryProj (index : Fin pairing.pairs.length) :
      [(contacts.entries.get index).contact.left.project faces,
       (contacts.entries.get index).contact.right.project faces] =
      [OrientedEdge.map patch.vertexLabels (pairing.pairs[index.val]'index.isLt).first,
       OrientedEdge.map patch.vertexLabels (pairing.pairs[index.val]'index.isLt).second] := by
    subst originalContacts
    unfold BoundaryContactBank.build
    rw [Data.Vector.DependentVector.ofFn_get]
    unfold BoundaryContactSources.build
    dsimp only
    rw [sourceEdge_project, sourceEdge_project]
  have aux : ∀ (pairs : List (ProjectedEdgePair patch.vertexLabels)),
      (ProjectedEdgePair.occurrences pairs).map (OrientedEdge.map patch.vertexLabels) =
        (List.ofFn fun index : Fin pairs.length =>
          [OrientedEdge.map patch.vertexLabels (pairs[index.val]'index.isLt).first,
           OrientedEdge.map patch.vertexLabels (pairs[index.val]'index.isLt).second]).flatten := by
    intro pairs
    induction pairs with
    | nil => rfl
    | cons head tail ih =>
      rw [OfFn.Basic.ofFn_succ]
      change OrientedEdge.map patch.vertexLabels head.first ::
          OrientedEdge.map patch.vertexLabels head.second ::
          (ProjectedEdgePair.occurrences tail).map (OrientedEdge.map patch.vertexLabels) =
        [OrientedEdge.map patch.vertexLabels head.first, OrientedEdge.map patch.vertexLabels head.second] ++
          (List.ofFn fun index : Fin tail.length =>
            [OrientedEdge.map patch.vertexLabels (tail[index.val]'index.isLt).first,
             OrientedEdge.map patch.vertexLabels (tail[index.val]'index.isLt).second]).flatten
      rw [ih]; rfl
  have flatMapOfFn {α β : Type} {n : Nat} (f : Fin n → α) (g : α → List β) :
      (List.ofFn f).flatMap g = (List.ofFn fun i => g (f i)).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, Flatten.flatMap_cons]
      exact congrArg (g (f 0) ++ ·) (ih fun i => f i.succ)
  have rhsEq : (List.ofFn fun index : Fin pairing.pairs.length => (contacts.entries.get index).contact).flatMap
      (fun c => [c.left.project faces, c.right.project faces]) =
      (List.ofFn fun index : Fin pairing.pairs.length =>
        [OrientedEdge.map patch.vertexLabels (pairing.pairs[index.val]'index.isLt).first,
         OrientedEdge.map patch.vertexLabels (pairing.pairs[index.val]'index.isLt).second]).flatten := by
    rw [flatMapOfFn]
    exact congrArg List.flatten (OfFn.Basic.ofFn_congr entryProj)
  exact (aux pairing.pairs).trans rhsEq.symm

/-- On a closed single polygon with complete boundary pairing, every directed triangle side occurs
exactly once across the internal seam contacts and exposed boundary contacts. -/
public theorem closed_surface_edges_perm {forest : SewingForest faces} (polygon : SinglePolygon forest)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing) :
    List.Perm (triangleEdgeOccurrences faces)
      ((bank.entries ++ contacts.contacts).flatMap fun c => [c.left.project faces, c.right.project faces]) := by
  have hCov : List.Perm (triangleEdgeOccurrences faces)
      (polygon.patch.faceIndices.flatMap fun i => (faces i).boundary) :=
    Permutation.symm (Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon.originalEdges_coverage
      polygon)
  have hAsm := assembly_edges_perm polygon.patch.assembly
  have hPair : List.Perm polygon.patch.boundary
      (contacts.contacts.flatMap fun c => [c.left.project faces, c.right.project faces]) := by
    have hCut : List.Perm polygon.patch.cut.boundary (ProjectedEdgePair.occurrences pairing.pairs) := by
      have hInc := EdgeReordering.toPerm pairing.incidence
      rw [emptyBoundary] at hInc
      exact hInc
    have hMapped := Permutation.map (OrientedEdge.map polygon.patch.cut.vertexLabels) hCut
    rw [polygon.patch.cut.boundary_eq, exposed_occurrences_eq pairing contacts originalContacts] at hMapped
    exact hMapped
  rw [bank.entries_eq, Flatten.flatMap_append]
  have hJoin := perm_append hPair (Permutation.refl
    ((sourceContacts polygon.patch.assembly).flatMap fun c => [c.left.project faces, c.right.project faces]))
  exact hCov.trans (hAsm.trans (hJoin.trans (perm_append_comm_local _ _)))

/-- Look up the value assigned to the unique directed face edge matching `edge`. -/
private def lookupFaceEdge (defect : SourceEdge faceCount → Canonical)
    (edge : OrientedEdge vertexCount) : List (Fin faceCount) → Canonical
  | [] => 0
  | i :: rest =>
    if edge = (faces i).edge 0 then defect ⟨i, 0, 1⟩
    else if edge = (faces i).edge 1 then defect ⟨i, 1, 2⟩
    else if edge = (faces i).edge 2 then defect ⟨i, 2, 0⟩
    else lookupFaceEdge defect edge rest

/-- On any duplicate-free list containing `se.source`, `lookupFaceEdge` reads back `defect se` at `se.project faces`. -/
private theorem lookupFaceEdge_project (unique : (triangleEdgeOccurrences faces).Nodup)
    (defect : SourceEdge faceCount → Canonical)
    (se : SourceEdge faceCount) (cyclic : se.last = cyclicSuccessor (by decide) se.first) :
    ∀ (indices : List (Fin faceCount)), se.source ∈ indices →
      lookupFaceEdge (faces := faces) defect (se.project faces) indices = defect se
  | [], mem => (List.not_mem_nil mem).elim
  | i :: rest, mem => by
    unfold lookupFaceEdge
    have hProj : se.project faces = (faces se.source).edge se.first := se.project_eq_edge cyclic
    have hEq (s : Fin 3) (c : SourceEdge faceCount) (hc : c = ⟨i, s, cyclicSuccessor (by decide) s⟩)
        (hMatch : se.project faces = (faces i).edge s) : defect c = defect se := by
      have hSame : (faces se.source).edge se.first = (faces i).edge s := hProj.symm.trans hMatch
      have ⟨hFace, hSide⟩ := edge_indices_eq_of_nodup faces unique se.source i se.first s hSame
      have hSe : c = se := by
        rw [hc]
        cases se with
        | mk src fst lst =>
          dsimp only at hFace hSide cyclic
          subst hFace; subst hSide; subst cyclic; rfl
      exact congrArg defect hSe
    by_cases h0 : se.project faces = (faces i).edge 0
    · rw [ite_eq_left h0]; exact hEq 0 ⟨i, 0, 1⟩ rfl h0
    · rw [ite_eq_right h0]
      by_cases h1 : se.project faces = (faces i).edge 1
      · rw [ite_eq_left h1]; exact hEq 1 ⟨i, 1, 2⟩ rfl h1
      · rw [ite_eq_right h1]
        by_cases h2 : se.project faces = (faces i).edge 2
        · rw [ite_eq_left h2]; exact hEq 2 ⟨i, 2, 0⟩ rfl h2
        · rw [ite_eq_right h2]
          rcases Membership.mem_cons.mp mem with rfl | memRest
          · cases seFirst : se.first using Fin.cases with
            | zero => exact (h0 (hProj.trans (congrArg (faces se.source).edge seFirst))).elim
            | succ k =>
              cases k using Fin.cases with
              | zero => exact (h1 (hProj.trans (congrArg (faces se.source).edge seFirst))).elim
              | succ m =>
                cases m using Fin.cases with
                | zero => exact (h2 (hProj.trans (congrArg (faces se.source).edge seFirst))).elim
                | succ z => exact Fin.elim0 z
          · exact lookupFaceEdge_project unique defect se cyclic rest memRest

/-- `gaussianListSum` of `lookupFaceEdge` over `triangleEdgeOccurrences faces` equals the face-wise sum of the three
edge defects. -/
private theorem sumFin_three_edges_eq_lookup (unique : (triangleEdgeOccurrences faces).Nodup)
    (defect : SourceEdge faceCount → Canonical) :
    sumFin (fun f : Fin faceCount => defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩) =
      gaussianListSum ((triangleEdgeOccurrences faces).map
        (fun e => lookupFaceEdge (faces := faces) defect e (List.ofFn id))) := by
  let read : OrientedEdge vertexCount → Canonical :=
    fun e => lookupFaceEdge (faces := faces) defect e (List.ofFn id)
  have hRead (f : Fin faceCount) (s : Fin 3) (e : SourceEdge faceCount)
      (he : e = ⟨f, s, cyclicSuccessor (by decide) s⟩) :
      read ((faces f).edge s) = defect e := by
    have hProj : e.project faces = (faces f).edge s := by
      rw [he]
      exact SourceEdge.project_eq_edge ⟨f, s, cyclicSuccessor (by decide) s⟩ rfl
    rw [← hProj]
    exact lookupFaceEdge_project unique defect e (by rw [he]) (List.ofFn id)
      (by rw [he]; exact OfFn.Basic.mem_ofFn.mpr ⟨f, rfl⟩)
  have hFace (f : Fin faceCount) :
      defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩ =
        gaussianListSum ((faces f).boundary.map read) := by
    change defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩ =
      read ((faces f).edge 0) + (read ((faces f).edge 1) + (read ((faces f).edge 2) + 0))
    rw [hRead f 0 ⟨f, 0, 1⟩ rfl, hRead f 1 ⟨f, 1, 2⟩ rfl, hRead f 2 ⟨f, 2, 0⟩ rfl]
    ring1
  rw [sumFin_congr hFace, sumFin_eq_gaussianListSum_ofFn]
  have aux (rows : List (OrientedTriangle vertexCount)) :
      gaussianListSum (rows.map fun t => gaussianListSum (t.boundary.map read)) =
        gaussianListSum ((rows.flatMap OrientedTriangle.boundary).map read) := by
    induction rows with
    | nil => rfl
    | cons head tail ih =>
      change gaussianListSum (head.boundary.map read) +
          gaussianListSum (tail.map fun t => gaussianListSum (t.boundary.map read)) =
        gaussianListSum ((head.boundary ++ tail.flatMap OrientedTriangle.boundary).map read)
      rw [Map.map_append, gaussianListSum_append, ih]
  have hOfFn : List.ofFn (fun f : Fin faceCount => gaussianListSum ((faces f).boundary.map read)) =
      (List.ofFn faces).map (fun t => gaussianListSum (t.boundary.map read)) := by
    rw [OfFn.Basic.map_ofFn]; rfl
  rw [hOfFn]
  exact aux (List.ofFn faces)

/-- Map `lookupFaceEdge` over a list of cyclic contacts to the sum of `defect c.left + defect c.right`. -/
private theorem lookup_contacts_eq (unique : (triangleEdgeOccurrences faces).Nodup)
    (defect : SourceEdge faceCount → Canonical)
    (items : List (SourceContact faces))
    (cyclic : ∀ c ∈ items, c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first) :
    gaussianListSum ((items.flatMap fun c => [c.left.project faces, c.right.project faces]).map
        (fun e => lookupFaceEdge (faces := faces) defect e (List.ofFn id))) =
      gaussianListSum (items.map fun c => defect c.left + defect c.right) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    have hc := cyclic head List.mem_cons_self
    have hL := lookupFaceEdge_project unique defect head.left hc.1 (List.ofFn id)
      (OfFn.Basic.mem_ofFn.mpr ⟨head.left.source, rfl⟩)
    have hR := lookupFaceEdge_project unique defect head.right hc.2 (List.ofFn id)
      (OfFn.Basic.mem_ofFn.mpr ⟨head.right.source, rfl⟩)
    change lookupFaceEdge (faces := faces) defect (head.left.project faces) (List.ofFn id) +
        (lookupFaceEdge (faces := faces) defect (head.right.project faces) (List.ofFn id) +
          gaussianListSum ((tail.flatMap fun c => [c.left.project faces, c.right.project faces]).map
            (fun e => lookupFaceEdge (faces := faces) defect e (List.ofFn id)))) =
      (defect head.left + defect head.right) + gaussianListSum (tail.map fun c => defect c.left + defect c.right)
    rw [hL, hR, ih (fun c hc => cyclic c (List.mem_cons_of_mem _ hc))]
    ring1

/-- Any face-edge additive function summed over all `3 * faceCount` positive face edges equals the sum over
internal seam contacts plus the sum over exposed cut contacts. -/
public theorem sumFin_faceEdges_eq_contacts {forest : SewingForest faces} (polygon : SinglePolygon forest)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    (defect : SourceEdge faceCount → Canonical) :
    sumFin (fun f : Fin faceCount => defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩) =
      gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
        sumFin (fun index : Fin pairing.pairs.length =>
          defect (contacts.entries.get index).contact.left +
            defect (contacts.entries.get index).contact.right) := by
  let read : OrientedEdge vertexCount → Canonical :=
    fun e => lookupFaceEdge (faces := faces) defect e (List.ofFn id)
  have hPerm := Permutation.map read
    (closed_surface_edges_perm polygon bank pairing emptyBoundary contacts originalContacts)
  have hBankCyclic : ∀ c ∈ bank.entries,
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first := fun c hc =>
    sourceContacts_cyclic polygon.patch.assembly c (bank.entries_eq ▸ hc)
  have hExpCyclic : ∀ c ∈ contacts.contacts,
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first := by
    intro c hc
    rw [contacts.contacts_eq] at hc
    rcases OfFn.Basic.mem_ofFn.mp hc with ⟨idx, rfl⟩
    exact originalContacts.symm ▸ BoundaryContactBank.build_cyclic polygon.patch.cut pairing idx
  have hAllCyclic : ∀ c ∈ bank.entries ++ contacts.contacts,
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
      c.right.last = cyclicSuccessor (by decide) c.right.first := fun c hc => by
    rcases Membership.mem_append.mp hc with hL | hR
    · exact hBankCyclic c hL
    · exact hExpCyclic c hR
  have hExposedSum : gaussianListSum (contacts.contacts.map fun c => defect c.left + defect c.right) =
      sumFin (fun index : Fin pairing.pairs.length =>
        defect (contacts.entries.get index).contact.left +
          defect (contacts.entries.get index).contact.right) := by
    rw [contacts.contacts_eq, OfFn.Basic.map_ofFn, sumFin_eq_gaussianListSum_ofFn]
    rfl
  calc
    sumFin (fun f : Fin faceCount => defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩)
      = gaussianListSum ((triangleEdgeOccurrences faces).map read) :=
          sumFin_three_edges_eq_lookup unique defect
    _ = gaussianListSum (((bank.entries ++ contacts.contacts).flatMap
          fun c => [c.left.project faces, c.right.project faces]).map read) :=
          gaussianListSum_perm hPerm
    _ = gaussianListSum ((bank.entries ++ contacts.contacts).map fun c => defect c.left + defect c.right) :=
          lookup_contacts_eq unique defect (bank.entries ++ contacts.contacts) hAllCyclic
    _ = gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
          gaussianListSum (contacts.contacts.map fun c => defect c.left + defect c.right) := by
          rw [Map.map_append, gaussianListSum_append]
    _ = gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
          sumFin (fun index : Fin pairing.pairs.length =>
            defect (contacts.entries.get index).contact.left +
              defect (contacts.entries.get index).contact.right) := by
          rw [hExposedSum]

/-- Subtraction distributes over `sumFin` of Gaussian rationals. -/
private theorem sumFin_sub {count : Nat} (left right : Fin count → Canonical) :
    sumFin (fun index => left index - right index) = sumFin left - sumFin right := by
  induction count with
  | zero =>
    have h1 : sumFin (fun index : Fin 0 => left index - right index) = 0 :=
      (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h2 : sumFin left = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    have h3 : sumFin right = 0 := (sumFin_congr fun i => Fin.elim0 i).trans sumFin_zero
    rw [h1, h2, h3]; ring1
  | succ count ih =>
    rw [sumFin_succ, sumFin_succ, sumFin_succ, ih fun i => left i.succ,
      show left 0 - right 0 + (sumFin (fun i => left i.succ) - sumFin (fun i => right i.succ)) =
        (left 0 + sumFin (fun i => left i.succ)) - (right 0 + sumFin (fun i => right i.succ)) by ring1]

/-- Exact closed-surface decomposition of the coarse face wedge sum into subdivided face interiors
minus paired internal and exposed edge defects at any dyadic depth `depth`. -/
public theorem sumFin_triangleWedgeArea_eq_subdivided {forest : SewingForest faces}
    (polygon : SinglePolygon forest) (unique : (triangleEdgeOccurrences faces).Nodup)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    (read : Fin faceCount → Canonical → PrimitivePoint)
    (cornerPt : Fin faceCount → Fin 3 → Canonical) (depth : Nat) :
    let defect : SourceEdge faceCount → Canonical := fun se =>
      dyadicEdgeWedge (fun z => (read se.source z).sub (read se.source (cornerPt se.source se.first)))
        (cornerPt se.source se.first) (cornerPt se.source se.last) depth
    sumFin (fun f => triangleWedgeArea (read f (cornerPt f 0)) (read f (cornerPt f 1)) (read f (cornerPt f 2))) =
      sumFin (fun f => dyadicTriangleBoundaryWedge (read f) (cornerPt f 0) (cornerPt f 1) (cornerPt f 2) depth) -
        (gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
          sumFin (fun index : Fin pairing.pairs.length =>
            defect (contacts.entries.get index).contact.left +
              defect (contacts.entries.get index).contact.right)) := by
  intro defect
  have hEach (f : Fin faceCount) :
      triangleWedgeArea (read f (cornerPt f 0)) (read f (cornerPt f 1)) (read f (cornerPt f 2)) =
        dyadicTriangleBoundaryWedge (read f) (cornerPt f 0) (cornerPt f 1) (cornerPt f 2) depth -
          (defect ⟨f, 0, 1⟩ + defect ⟨f, 1, 2⟩ + defect ⟨f, 2, 0⟩) :=
    triangleWedgeArea_eq_dyadicBoundary_sub_edges (read f) (cornerPt f 0) (cornerPt f 1) (cornerPt f 2) depth
  rw [sumFin_congr hEach, sumFin_sub,
    sumFin_faceEdges_eq_contacts polygon unique bank pairing emptyBoundary contacts originalContacts defect]

/-- Edge-level dyadic defect of a face-indexed pair map and corner-point table at depth `d` (opaque to clients). -/
public def dyadicDefectOf {faceCount : Nat}
    (read : Fin faceCount → Canonical → PrimitivePoint)
    (cornerPt : Fin faceCount → Fin 3 → Canonical)
    (d : Nat) (se : SourceEdge faceCount) : Canonical :=
  dyadicEdgeWedge (fun z => (read se.source z).sub (read se.source (cornerPt se.source se.first)))
    (cornerPt se.source se.first) (cornerPt se.source se.last) d

/-- Explicit readback of opaque `dyadicDefectOf` into `dyadicEdgeWedge`. -/
public theorem dyadicDefectOf_eq {faceCount : Nat}
    (read : Fin faceCount → Canonical → PrimitivePoint)
    (cornerPt : Fin faceCount → Fin 3 → Canonical)
    (d : Nat) (se : SourceEdge faceCount) :
    dyadicDefectOf read cornerPt d se =
      dyadicEdgeWedge (fun z => (read se.source z).sub (read se.source (cornerPt se.source se.first)))
        (cornerPt se.source se.first) (cornerPt se.source se.last) d := by
  unfold dyadicDefectOf
  rfl

/-- Closed-surface decomposition of coarse triangle wedge sums stated directly in terms of opaque `dyadicDefectOf`. -/
public theorem sumFin_triangleWedgeArea_eq_subdivided_defect {vertexCount faceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount} {forest : SewingForest faces}
    (polygon : SinglePolygon forest) (unique : (triangleEdgeOccurrences faces).Nodup)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    (read : Fin faceCount → Canonical → PrimitivePoint)
    (cornerPt : Fin faceCount → Fin 3 → Canonical) (depth : Nat) :
    let defect := dyadicDefectOf read cornerPt depth
    sumFin (fun f => triangleWedgeArea (read f (cornerPt f 0)) (read f (cornerPt f 1)) (read f (cornerPt f 2))) =
      sumFin (fun f => dyadicTriangleBoundaryWedge (read f) (cornerPt f 0) (cornerPt f 1) (cornerPt f 2) depth) -
        (gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
          sumFin (fun index : Fin pairing.pairs.length =>
            defect (contacts.entries.get index).contact.left +
              defect (contacts.entries.get index).contact.right)) :=
  sumFin_triangleWedgeArea_eq_subdivided polygon unique bank pairing emptyBoundary contacts originalContacts
    read cornerPt depth

end PatchSplit

end Purelib.Curves.Superelliptic.Periods.HigherDegree
