module

public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega

/-!
# Order-grouped finite internal-edge cancellation

Tagging each edge with its original list position, sorting by
`(undirectedKey, pos)`, cancelling within each tiny equal-key run, and
restoring original position order produces the exact same `boundary` and
`internalEdges` lists as `EdgeCancellation.cancelEdges` in `O(E log E)` time.
-/

namespace Purelib.Topology.Mesh.EdgeCancellation.Sorted

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

variable {count : Nat}

set_option genInjectivity false in
/-- An oriented edge paired with its original sequential position in the input list. -/
private structure TaggedEdge (count : Nat) where
  /-- The original oriented edge. -/
  edge : OrientedEdge count
  /-- Its zero-based occurrence index in the input list. -/
  pos : Nat

/-- Tag each edge with its original sequential index starting from `offset`. -/
private def tagPositions : List (OrientedEdge count) → Nat → List (TaggedEdge count)
  | [], _ => []
  | edge :: tail, offset => ⟨edge, offset⟩ :: tagPositions tail (offset + 1)

/-- Dropping position tags recovers the original edge list identically. -/
private theorem map_tagPositions :
    ∀ (edges : List (OrientedEdge count)) (offset : Nat),
      (tagPositions edges offset).map TaggedEdge.edge = edges
  | [], _ => rfl
  | edge :: tail, offset => congrArg (List.cons edge) (map_tagPositions tail (offset + 1))

/-- Undirected endpoint pair of an oriented edge, invariant under reversal. -/
private def undirectedKey (edge : OrientedEdge count) : Nat × Nat :=
  if edge.start.val ≤ edge.finish.val then
    (edge.start.val, edge.finish.val)
  else
    (edge.finish.val, edge.start.val)

/-- Reversing an oriented edge preserves its undirected endpoint pair. -/
private theorem undirectedKey_reverse (edge : OrientedEdge count) :
    undirectedKey edge.reverse = undirectedKey edge := by
  cases edge with
  | mk start finish =>
      change (if finish.val ≤ start.val then (finish.val, start.val) else (start.val, finish.val)) =
        (if start.val ≤ finish.val then (start.val, finish.val) else (finish.val, start.val))
      by_cases h1 : finish.val ≤ start.val
      · rw [ite_eq_left h1]
        by_cases h2 : start.val ≤ finish.val
        · rw [ite_eq_left h2]
          have eq : start.val = finish.val := Nat.le_antisymm h2 h1
          rw [eq]
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
        have h2 : start.val ≤ finish.val := by omega0
        rw [ite_eq_left h2]

/-- Lexicographic weak order on `(Nat × Nat) × Nat` keys `(undirectedKey, pos)`. -/
private def pairKeyLe (left right : Nat × Nat) : Prop :=
  left.1 < right.1 ∨ (left.1 = right.1 ∧ left.2 ≤ right.2)

/-- Executable Boolean test for `pairKeyLe`. -/
private def pairKeyLeBool (left right : Nat × Nat) : Bool :=
  if left.1 < right.1 then true
  else if left.1 = right.1 then decide (left.2 ≤ right.2)
  else false

/-- `pairKeyLe` is transitive. -/
private theorem pairKeyLe_trans {a b c : Nat × Nat} (hab : pairKeyLe a b) (hbc : pairKeyLe b c) :
    pairKeyLe a c := by
  rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with h3 | ⟨e3, h4⟩
  · exact Or.inl (Nat.lt_trans h1 h3)
  · exact Or.inl (e3 ▸ h1)
  · exact Or.inl (e1.symm ▸ h3)
  · exact Or.inr ⟨e1.trans e3, Nat.le_trans h2 h4⟩

/-- `pairKeyLe` is antisymmetric. -/
private theorem pairKeyLe_antisymm {a b : Nat × Nat} (hab : pairKeyLe a b) (hba : pairKeyLe b a) : a = b := by
  cases a with
  | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
          rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hba with h3 | ⟨e3, h4⟩
          · exact False.elim (Nat.lt_asymm h1 h3)
          · exact False.elim (Nat.lt_irrefl _ (e3 ▸ h1))
          · exact False.elim (Nat.lt_irrefl _ (e1 ▸ h3))
          · have e2 : a2 = b2 := Nat.le_antisymm h2 h4
            change a1 = b1 at e1
            rw [e1, e2]

/-- Weak order on tagged edges induced by `undirectedKey` then original `pos`. -/
private def taggedKeyLe (left right : TaggedEdge count) : Prop :=
  pairKeyLe (undirectedKey left.edge) (undirectedKey right.edge)

/-- Executable Boolean comparator for `(undirectedKey, pos)` on tagged edges. -/
private def taggedKeyLeBool (left right : TaggedEdge count) : Bool :=
  let kl := undirectedKey left.edge
  let kr := undirectedKey right.edge
  if kl = kr then decide (left.pos ≤ right.pos)
  else pairKeyLeBool kl kr

/-- `taggedKeyLeBool = true` certifies `taggedKeyLe`. -/
private theorem taggedKeyLe_of_bool_true {left right : TaggedEdge count}
    (h : taggedKeyLeBool left right = true) : taggedKeyLe left right := by
  unfold taggedKeyLeBool at h
  dsimp only at h
  by_cases heq : undirectedKey left.edge = undirectedKey right.edge
  · unfold taggedKeyLe pairKeyLe
    rw [heq]
    exact Or.inr ⟨rfl, Nat.le_refl _⟩
  · rw [ite_eq_right heq] at h
    unfold pairKeyLeBool at h
    unfold taggedKeyLe pairKeyLe
    by_cases hlt : (undirectedKey left.edge).1 < (undirectedKey right.edge).1
    · exact Or.inl hlt
    · rw [ite_eq_right hlt] at h
      by_cases he1 : (undirectedKey left.edge).1 = (undirectedKey right.edge).1
      · rw [ite_eq_left he1] at h
        exact Or.inr ⟨he1, of_decide_eq_true h⟩
      · rw [ite_eq_right he1] at h
        cases h

/-- `taggedKeyLeBool = false` certifies the reverse weak order `taggedKeyLe right left`. -/
private theorem taggedKeyLe_of_bool_false {left right : TaggedEdge count}
    (h : taggedKeyLeBool left right = false) : taggedKeyLe right left := by
  unfold taggedKeyLeBool at h
  dsimp only at h
  by_cases heq : undirectedKey left.edge = undirectedKey right.edge
  · unfold taggedKeyLe pairKeyLe
    rw [heq]
    exact Or.inr ⟨rfl, Nat.le_refl _⟩
  · rw [ite_eq_right heq] at h
    unfold pairKeyLeBool at h
    unfold taggedKeyLe pairKeyLe
    by_cases hlt : (undirectedKey left.edge).1 < (undirectedKey right.edge).1
    · rw [ite_eq_left hlt] at h
      cases h
    · rw [ite_eq_right hlt] at h
      by_cases he1 : (undirectedKey left.edge).1 = (undirectedKey right.edge).1
      · rw [ite_eq_left he1] at h
        have hgt : ¬ (undirectedKey left.edge).2 ≤ (undirectedKey right.edge).2 := fun le => by
          rw [decide_eq_true le] at h
          cases h
        exact Or.inr ⟨he1.symm, by omega0⟩
      · exact Or.inl (by omega0)

/-- An occurrence reordering preserves list membership in both directions. -/
private theorem reordering_mem {left right : List (OrientedEdge count)}
    (ordering : Stokes.EdgeReordering left right) :
    ∀ edge, edge ∈ right → edge ∈ left := by
  induction ordering with
  | nil => intro _ h; exact h
  | cons head _ ih =>
      intro edge member
      rcases Membership.mem_cons.mp member with same | inTail
      · exact Membership.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem head (ih edge inTail)
  | swap first second rest =>
      intro edge member
      rcases Membership.mem_cons.mp member with same | inTail
      · exact List.mem_cons_of_mem first (Membership.mem_cons.mpr (Or.inl same))
      · rcases Membership.mem_cons.mp inTail with same2 | inRest
        · exact Membership.mem_cons.mpr (Or.inl same2)
        · exact List.mem_cons_of_mem first (List.mem_cons_of_mem second inRest)
  | trans _ _ ih1 ih2 =>
      intro edge member
      exact ih1 edge (ih2 edge member)

/-- `List.reverseAux` is an occurrence reordering of concatenation. -/
private theorem reordering_reverseAux :
    ∀ (prefixList suffixList : List (OrientedEdge count)),
      Stokes.EdgeReordering (prefixList ++ suffixList) (List.reverseAux prefixList suffixList)
  | [], suffixList => EdgeReordering.refl suffixList
  | head :: tail, suffixList =>
      let step1 : Stokes.EdgeReordering (head :: (tail ++ suffixList)) (tail ++ head :: suffixList) :=
        EdgeReordering.move_head head tail suffixList
      .trans step1 (reordering_reverseAux tail (head :: suffixList))

/-- `List.reverse` is an occurrence reordering. -/
private theorem reordering_reverse (edges : List (OrientedEdge count)) :
    Stokes.EdgeReordering edges edges.reverse := by
  have h := reordering_reverseAux edges []
  rw [Append.append_nil] at h
  exact h

/-- `EdgeReordering` is symmetric. -/
private theorem reordering_symm {left right : List (OrientedEdge count)}
    (ordering : Stokes.EdgeReordering left right) :
    Stokes.EdgeReordering right left := by
  induction ordering with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge ih
  | swap first second rest => exact .swap second first rest
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- `EdgeReordering` preserves `Pairwise` for any symmetric relation. -/
private theorem pairwise_of_reordering {R : OrientedEdge count → OrientedEdge count → Prop}
    (R_symm : ∀ {a b}, R a b → R b a) {left right : List (OrientedEdge count)}
    (ordering : Stokes.EdgeReordering left right) :
    left.Pairwise R → right.Pairwise R := by
  induction ordering with
  | nil => intro h; exact h
  | cons edge ord ih =>
      intro h
      have ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
      exact List.pairwise_cons.mpr ⟨fun other mem => hHead other (reordering_mem ord other mem), ih hTail⟩
  | swap first second rest =>
      intro h
      have ⟨hFirst, hTail⟩ := List.pairwise_cons.mp h
      have ⟨hSecond, hRest⟩ := List.pairwise_cons.mp hTail
      have hFS : R first second := hFirst second List.mem_cons_self
      have hFR : ∀ x ∈ rest, R first x := fun x hx => hFirst x (List.mem_cons_of_mem second hx)
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hFR, hRest⟩⟩
      intro x hx
      rcases Membership.mem_cons.mp hx with rfl | hxRest
      · exact R_symm hFS
      · exact hSecond x hxRest
  | trans _ _ ih1 ih2 => intro h; exact ih2 (ih1 h)

/-- `pairedEdgeOccurrences` distributes over list concatenation. -/
private theorem pairedEdgeOccurrences_append :
    ∀ (left right : List (OrientedEdge count)),
      Stokes.pairedEdgeOccurrences (left ++ right) =
        Stokes.pairedEdgeOccurrences left ++ Stokes.pairedEdgeOccurrences right
  | [], right => rfl
  | edge :: tail, right => by
      change edge :: edge.reverse :: Stokes.pairedEdgeOccurrences (tail ++ right) =
        edge :: edge.reverse :: (Stokes.pairedEdgeOccurrences tail ++ Stokes.pairedEdgeOccurrences right)
      rw [pairedEdgeOccurrences_append tail right]

/-- `EdgeReordering` on internal edge representatives lifts to `pairedEdgeOccurrences`. -/
private theorem pairedEdgeOccurrences_reordering {left right : List (OrientedEdge count)}
    (ordering : Stokes.EdgeReordering left right) :
    Stokes.EdgeReordering (Stokes.pairedEdgeOccurrences left) (Stokes.pairedEdgeOccurrences right) := by
  induction ordering with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge (.cons edge.reverse ih)
  | swap first second rest =>
      exact EdgeReordering.append_swap [first, first.reverse] [second, second.reverse]
        (Stokes.pairedEdgeOccurrences rest)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- `map` commutes with `List.reverseAux`. -/
private theorem map_reverseAux {Alpha Beta : Type} (f : Alpha → Beta) :
    ∀ (left right : List Alpha),
      (List.reverseAux left right).map f = List.reverseAux (left.map f) (right.map f)
  | [], _ => rfl
  | head :: tail, right => map_reverseAux f tail (head :: right)

/-- `map` commutes with `List.reverse`. -/
private theorem map_reverse {Alpha Beta : Type} (f : Alpha → Beta) (xs : List Alpha) :
    xs.reverse.map f = (xs.map f).reverse :=
  map_reverseAux f xs []

/-- Tail-recursive alternating split on tagged edges. -/
private def splitAltLoop :
    List (TaggedEdge count) → List (TaggedEdge count) → List (TaggedEdge count) →
      List (TaggedEdge count) × List (TaggedEdge count)
  | [], leftAcc, rightAcc => (leftAcc, rightAcc)
  | head :: tail, leftAcc, rightAcc => splitAltLoop tail rightAcc (head :: leftAcc)

/-- Both output halves are nonempty whenever both initial accumulators are nonempty. -/
private theorem splitAltLoop_pos :
    ∀ (xs la ra : List (TaggedEdge count)),
      la.length ≥ 1 → ra.length ≥ 1 →
      (splitAltLoop xs la ra).1.length ≥ 1 ∧ (splitAltLoop xs la ra).2.length ≥ 1
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs', la, ra, _, h2 =>
      splitAltLoop_pos xs' ra (x :: la) h2 (by change la.length + 1 ≥ 1; omega0)

/-- Total length preservation for `splitAltLoop`. -/
private theorem splitAltLoop_sum :
    ∀ (edges leftAcc rightAcc : List (TaggedEdge count)),
      (splitAltLoop edges leftAcc rightAcc).1.length +
          (splitAltLoop edges leftAcc rightAcc).2.length =
        edges.length + leftAcc.length + rightAcc.length
  | [], leftAcc, rightAcc => by
      change leftAcc.length + rightAcc.length = 0 + leftAcc.length + rightAcc.length
      omega0
  | head :: tail, leftAcc, rightAcc => by
      change (splitAltLoop tail rightAcc (head :: leftAcc)).1.length +
          (splitAltLoop tail rightAcc (head :: leftAcc)).2.length =
        (tail.length + 1) + leftAcc.length + rightAcc.length
      rw [splitAltLoop_sum tail rightAcc (head :: leftAcc)]
      change tail.length + rightAcc.length + (leftAcc.length + 1) =
        (tail.length + 1) + leftAcc.length + rightAcc.length
      omega0

/-- Both halves produced from a list of at least two tagged edges are strictly shorter than the input. -/
private theorem splitAltLoop_lt (a b : TaggedEdge count) (rest : List (TaggedEdge count)) :
    (splitAltLoop (a :: b :: rest) [] []).1.length < (a :: b :: rest).length ∧
    (splitAltLoop (a :: b :: rest) [] []).2.length < (a :: b :: rest).length := by
  have hSum := splitAltLoop_sum rest [a] [b]
  have ⟨h1, h2⟩ := splitAltLoop_pos rest [a] [b] (Nat.le_refl 1) (Nat.le_refl 1)
  change (splitAltLoop rest [a] [b]).1.length < rest.length + 2 ∧
    (splitAltLoop rest [a] [b]).2.length < rest.length + 2
  change (splitAltLoop rest [a] [b]).1.length + (splitAltLoop rest [a] [b]).2.length =
    rest.length + 1 + 1 at hSum
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.le_refl _) (by
      have h := Nat.add_le_add_left h2 (splitAltLoop rest [a] [b]).1.length
      rw [hSum] at h
      exact Nat.lt_of_succ_le h)
  · exact Nat.lt_of_le_of_lt (Nat.le_refl _) (by
      have h := Nat.add_le_add_right h1 (splitAltLoop rest [a] [b]).2.length
      rw [Nat.add_comm 1 _, hSum] at h
      exact Nat.lt_of_succ_le h)

/-- Edge-reordering certificate for `splitAltLoop` after projecting `.edge`. -/
private theorem splitAltLoop_reordering :
    ∀ (edges leftAcc rightAcc : List (TaggedEdge count)),
      Stokes.EdgeReordering ((edges ++ leftAcc ++ rightAcc).map TaggedEdge.edge)
        (((splitAltLoop edges leftAcc rightAcc).1 ++ (splitAltLoop edges leftAcc rightAcc).2).map TaggedEdge.edge)
  | [], leftAcc, rightAcc => EdgeReordering.refl _
  | head :: tail, leftAcc, rightAcc => by
      have ih := splitAltLoop_reordering tail rightAcc (head :: leftAcc)
      have step : Stokes.EdgeReordering (((head :: tail) ++ leftAcc ++ rightAcc).map TaggedEdge.edge)
          ((tail ++ rightAcc ++ (head :: leftAcc)).map TaggedEdge.edge) := by
        rw [List.cons_append, List.cons_append, List.map_cons, Map.map_append, Map.map_append,
          Map.map_append, Map.map_append, List.map_cons]
        have s1 : Stokes.EdgeReordering
            (tail.map TaggedEdge.edge ++ (leftAcc.map TaggedEdge.edge ++ rightAcc.map TaggedEdge.edge))
            (tail.map TaggedEdge.edge ++ (rightAcc.map TaggedEdge.edge ++ leftAcc.map TaggedEdge.edge)) :=
          EdgeReordering.append_left (tail.map TaggedEdge.edge) (by
            have sw := EdgeReordering.append_swap (leftAcc.map TaggedEdge.edge) (rightAcc.map TaggedEdge.edge) []
            rw [Append.append_nil, Append.append_nil] at sw
            exact sw)
        have h1 : Stokes.EdgeReordering
            (head.edge ::
              (tail.map TaggedEdge.edge ++ (leftAcc.map TaggedEdge.edge ++ rightAcc.map TaggedEdge.edge)))
            (head.edge ::
              (tail.map TaggedEdge.edge ++ (rightAcc.map TaggedEdge.edge ++ leftAcc.map TaggedEdge.edge))) :=
          .cons head.edge s1
        have h2 : Stokes.EdgeReordering
            (head.edge :: ((tail.map TaggedEdge.edge ++ rightAcc.map TaggedEdge.edge) ++ leftAcc.map TaggedEdge.edge))
            ((tail.map TaggedEdge.edge ++ rightAcc.map TaggedEdge.edge) ++ head.edge :: leftAcc.map TaggedEdge.edge) :=
          EdgeReordering.move_head head.edge (tail.map TaggedEdge.edge ++ rightAcc.map TaggedEdge.edge)
            (leftAcc.map TaggedEdge.edge)
        rw [Append.append_assoc]
        exact .trans h1 (by rw [← Append.append_assoc]; exact h2)
      exact .trans step ih

/-- Structurally recursive tail-recursive merge of two tagged edge lists using comparator `cmp`. -/
private def mergeLoop (cmp : TaggedEdge count → TaggedEdge count → Bool) :
    Nat → List (TaggedEdge count) → List (TaggedEdge count) → List (TaggedEdge count) →
      List (TaggedEdge count)
  | 0, left, right, acc => List.reverseAux acc (left ++ right)
  | _ + 1, [], right, acc => List.reverseAux acc right
  | _ + 1, left, [], acc => List.reverseAux acc left
  | fuel + 1, a :: as, b :: bs, acc =>
      if cmp a b then
        mergeLoop cmp fuel as (b :: bs) (a :: acc)
      else
        mergeLoop cmp fuel (a :: as) bs (b :: acc)

/-- Reordering certificate for `mergeLoop` under any Boolean comparator. -/
private theorem mergeLoop_reordering (cmp : TaggedEdge count → TaggedEdge count → Bool) :
    ∀ (fuel : Nat) (left right acc : List (TaggedEdge count)),
      Stokes.EdgeReordering ((acc ++ left ++ right).map TaggedEdge.edge)
        ((mergeLoop cmp fuel left right acc).map TaggedEdge.edge)
  | 0, left, right, acc => by
      change Stokes.EdgeReordering ((acc ++ left ++ right).map TaggedEdge.edge)
        ((List.reverseAux acc (left ++ right)).map TaggedEdge.edge)
      rw [map_reverseAux, Map.map_append, Map.map_append, Map.map_append, Append.append_assoc]
      exact reordering_reverseAux (acc.map TaggedEdge.edge) (left.map TaggedEdge.edge ++ right.map TaggedEdge.edge)
  | _ + 1, [], right, acc => by
      change Stokes.EdgeReordering ((acc ++ [] ++ right).map TaggedEdge.edge)
        ((List.reverseAux acc right).map TaggedEdge.edge)
      rw [Append.append_nil, map_reverseAux, Map.map_append]
      exact reordering_reverseAux (acc.map TaggedEdge.edge) (right.map TaggedEdge.edge)
  | _ + 1, a :: as, [], acc => by
      change Stokes.EdgeReordering ((acc ++ (a :: as) ++ []).map TaggedEdge.edge)
        ((List.reverseAux acc (a :: as)).map TaggedEdge.edge)
      rw [Append.append_nil, map_reverseAux, Map.map_append]
      exact reordering_reverseAux (acc.map TaggedEdge.edge) ((a :: as).map TaggedEdge.edge)
  | fuel + 1, a :: as, b :: bs, acc => by
      unfold mergeLoop
      by_cases h : cmp a b = true
      · rw [h]
        have ih := mergeLoop_reordering cmp fuel as (b :: bs) (a :: acc)
        have step : Stokes.EdgeReordering ((acc ++ (a :: as) ++ (b :: bs)).map TaggedEdge.edge)
            (((a :: acc) ++ as ++ (b :: bs)).map TaggedEdge.edge) := by
          have mv := EdgeReordering.move_head a.edge (acc.map TaggedEdge.edge)
            (as.map TaggedEdge.edge ++ (b :: bs).map TaggedEdge.edge)
          simpa only [Map.map_append, List.map_cons, List.cons_append, Append.append_assoc] using
            reordering_symm mv
        exact .trans step ih
      · have hf : cmp a b = false := by
          cases hval : cmp a b with
          | false => rfl
          | true => exact False.elim (h hval)
        rw [hf]
        have ih := mergeLoop_reordering cmp fuel (a :: as) bs (b :: acc)
        have step : Stokes.EdgeReordering ((acc ++ (a :: as) ++ (b :: bs)).map TaggedEdge.edge)
            (((b :: acc) ++ (a :: as) ++ bs).map TaggedEdge.edge) := by
          have mv := EdgeReordering.move_head b.edge
            (acc.map TaggedEdge.edge ++ (a :: as).map TaggedEdge.edge) (bs.map TaggedEdge.edge)
          simpa only [Map.map_append, List.map_cons, List.cons_append, Append.append_assoc] using
            reordering_symm mv
        exact .trans step ih

/-- Prepending a reversed sorted prefix before a sorted suffix preserves `Pairwise`. -/
private theorem pairwise_reverseAux {Alpha : Type} (R : Alpha → Alpha → Prop) :
    ∀ (acc tail : List Alpha),
      acc.Pairwise (fun x y => R y x) →
      tail.Pairwise R →
      (∀ a ∈ acc, ∀ t ∈ tail, R a t) →
      (List.reverseAux acc tail).Pairwise R
  | [], tail, _, hTail, _ => hTail
  | a :: as, tail, hAcc, hTail, hCross => by
      have ⟨hHead, hAs⟩ := List.pairwise_cons.mp hAcc
      have hATail : ∀ t ∈ tail, R a t := fun t ht => hCross a List.mem_cons_self t ht
      have hNewTail : (a :: tail).Pairwise R := List.pairwise_cons.mpr ⟨hATail, hTail⟩
      have hNewCross : ∀ x ∈ as, ∀ t ∈ a :: tail, R x t := by
        intro x hx t ht
        rcases Membership.mem_cons.mp ht with rfl | ht'
        · exact hHead x hx
        · exact hCross x (List.mem_cons_of_mem a hx) t ht'
      exact pairwise_reverseAux R as (a :: tail) hAs hNewTail hNewCross

/-- `mergeLoop taggedKeyLeBool` preserves `Pairwise taggedKeyLe`. -/
private theorem mergeLoop_pairwise :
    ∀ (fuel : Nat) (left right acc : List (TaggedEdge count)),
      left.length + right.length ≤ fuel →
      left.Pairwise taggedKeyLe →
      right.Pairwise taggedKeyLe →
      acc.Pairwise (fun x y => taggedKeyLe y x) →
      (∀ x ∈ acc, ∀ l ∈ left, taggedKeyLe x l) →
      (∀ x ∈ acc, ∀ r ∈ right, taggedKeyLe x r) →
      (mergeLoop taggedKeyLeBool fuel left right acc).Pairwise taggedKeyLe
  | 0, [], [], acc, _, _, _, hAcc, _, _ => by
      change (List.reverseAux acc []).Pairwise taggedKeyLe
      exact pairwise_reverseAux taggedKeyLe acc [] hAcc .nil (fun _ _ _ h => by nomatch h)
  | 0, _ :: _, _, _, hFuel, _, _, _, _, _ =>
      False.elim (by simp only [List.length_cons] at hFuel; omega0)
  | 0, [], _ :: _, _, hFuel, _, _, _, _, _ =>
      False.elim (by simp only [List.length_nil, List.length_cons] at hFuel; omega0)
  | _ + 1, [], right, acc, _, _, hRight, hAcc, _, hAccR => by
      change (List.reverseAux acc right).Pairwise taggedKeyLe
      exact pairwise_reverseAux taggedKeyLe acc right hAcc hRight hAccR
  | _ + 1, a :: as, [], acc, _, hLeft, _, hAcc, hAccL, _ => by
      change (List.reverseAux acc (a :: as)).Pairwise taggedKeyLe
      exact pairwise_reverseAux taggedKeyLe acc (a :: as) hAcc hLeft hAccL
  | fuel + 1, a :: as, b :: bs, acc, hFuel, hLeft, hRight, hAcc, hAccL, hAccR => by
      unfold mergeLoop
      have ⟨hALeft, hAs⟩ := List.pairwise_cons.mp hLeft
      have ⟨hBRight, hBs⟩ := List.pairwise_cons.mp hRight
      cases hcmp : taggedKeyLeBool a b with
      | true =>
          have hAB : taggedKeyLe a b := taggedKeyLe_of_bool_true hcmp
          have hAccNew : (a :: acc).Pairwise (fun x y => taggedKeyLe y x) :=
            List.pairwise_cons.mpr ⟨fun x hx => hAccL x hx a List.mem_cons_self, hAcc⟩
          have hAccLNew : ∀ x ∈ a :: acc, ∀ l ∈ as, taggedKeyLe x l := by
            intro x hx l hl
            rcases Membership.mem_cons.mp hx with rfl | hx'
            · exact hALeft l hl
            · exact hAccL x hx' l (List.mem_cons_of_mem a hl)
          have hAccRNew : ∀ x ∈ a :: acc, ∀ r ∈ b :: bs, taggedKeyLe x r := by
            intro x hx r hr
            rcases Membership.mem_cons.mp hx with rfl | hx'
            · rcases Membership.mem_cons.mp hr with rfl | hr'
              · exact hAB
              · exact pairKeyLe_trans hAB (hBRight r hr')
            · exact hAccR x hx' r hr
          have hNextFuel : as.length + (b :: bs).length ≤ fuel := by
            simp only [List.length_cons] at hFuel ⊢; omega0
          exact mergeLoop_pairwise fuel as (b :: bs) (a :: acc) hNextFuel hAs hRight hAccNew hAccLNew hAccRNew
      | false =>
          have hBA : taggedKeyLe b a := taggedKeyLe_of_bool_false hcmp
          have hAccNew : (b :: acc).Pairwise (fun x y => taggedKeyLe y x) :=
            List.pairwise_cons.mpr ⟨fun x hx => hAccR x hx b List.mem_cons_self, hAcc⟩
          have hAccLNew : ∀ x ∈ b :: acc, ∀ l ∈ a :: as, taggedKeyLe x l := by
            intro x hx l hl
            rcases Membership.mem_cons.mp hx with rfl | hx'
            · rcases Membership.mem_cons.mp hl with rfl | hl'
              · exact hBA
              · exact pairKeyLe_trans hBA (hALeft l hl')
            · exact hAccL x hx' l hl
          have hAccRNew : ∀ x ∈ b :: acc, ∀ r ∈ bs, taggedKeyLe x r := by
            intro x hx r hr
            rcases Membership.mem_cons.mp hx with rfl | hx'
            · exact hBRight r hr
            · exact hAccR x hx' r (List.mem_cons_of_mem b hr)
          have hNextFuel : (a :: as).length + bs.length ≤ fuel := by
            simp only [List.length_cons] at hFuel ⊢; omega0
          exact mergeLoop_pairwise fuel (a :: as) bs (b :: acc) hNextFuel hLeft hBs hAccNew hAccLNew hAccRNew

/-- Fuel-bounded certified merge sort on tagged edges by `(undirectedKey, pos)`. -/
private def sortByKeyFuel :
    (fuel : Nat) → (edges : List (TaggedEdge count)) → edges.length ≤ fuel →
      { sorted : List (TaggedEdge count) //
        Stokes.EdgeReordering (edges.map TaggedEdge.edge) (sorted.map TaggedEdge.edge) ∧
        sorted.Pairwise taggedKeyLe }
  | 0, [], _ => ⟨[], .nil, .nil⟩
  | 0, _ :: _, bound => False.elim (Nat.not_succ_le_zero _ bound)
  | _ + 1, [], _ => ⟨[], .nil, .nil⟩
  | _ + 1, [a], _ => ⟨[a], EdgeReordering.refl [a.edge], .cons (fun _ h => by nomatch h) .nil⟩
  | fuel + 1, a :: b :: rest, bound =>
      let edges := a :: b :: rest
      let split := splitAltLoop edges [] []
      have hBoth : split.1.length < edges.length ∧ split.2.length < edges.length :=
        splitAltLoop_lt a b rest
      let leftRes := sortByKeyFuel fuel split.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hBoth.1 bound))
      let rightRes := sortByKeyFuel fuel split.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hBoth.2 bound))
      let mergeFuel := leftRes.val.length + rightRes.val.length
      let merged := mergeLoop taggedKeyLeBool mergeFuel leftRes.val rightRes.val []
      have hSplitOrd : Stokes.EdgeReordering (edges.map TaggedEdge.edge)
          ((split.1 ++ split.2).map TaggedEdge.edge) := by
        have h := splitAltLoop_reordering edges [] []
        rw [Append.append_nil, Append.append_nil] at h
        exact h
      have hSortOrd : Stokes.EdgeReordering ((split.1 ++ split.2).map TaggedEdge.edge)
          ((leftRes.val ++ rightRes.val).map TaggedEdge.edge) := by
        rw [Map.map_append, Map.map_append]
        exact .trans (EdgeReordering.append_right leftRes.property.1 (split.2.map TaggedEdge.edge))
          (EdgeReordering.append_left (leftRes.val.map TaggedEdge.edge) rightRes.property.1)
      have hMergeOrd : Stokes.EdgeReordering ((leftRes.val ++ rightRes.val).map TaggedEdge.edge)
          (merged.map TaggedEdge.edge) :=
        mergeLoop_reordering taggedKeyLeBool mergeFuel leftRes.val rightRes.val []
      have hMergePairwise : merged.Pairwise taggedKeyLe :=
        mergeLoop_pairwise mergeFuel leftRes.val rightRes.val [] (Nat.le_refl _)
          leftRes.property.2 rightRes.property.2 .nil
          (fun _ h => by nomatch h) (fun _ h => by nomatch h)
      ⟨merged, .trans hSplitOrd (.trans hSortOrd hMergeOrd), hMergePairwise⟩

/-- Fuel-bounded certified merge sort on tagged edges by original `.pos` (preserving exact `EdgeReordering`). -/
private def sortByPosFuel :
    (fuel : Nat) → (edges : List (TaggedEdge count)) → edges.length ≤ fuel →
      { sorted : List (TaggedEdge count) //
        Stokes.EdgeReordering (edges.map TaggedEdge.edge) (sorted.map TaggedEdge.edge) }
  | 0, [], _ => ⟨[], .nil⟩
  | 0, _ :: _, bound => False.elim (Nat.not_succ_le_zero _ bound)
  | _ + 1, [], _ => ⟨[], .nil⟩
  | _ + 1, [a], _ => ⟨[a], EdgeReordering.refl [a.edge]⟩
  | fuel + 1, a :: b :: rest, bound =>
      let edges := a :: b :: rest
      let split := splitAltLoop edges [] []
      have hBoth : split.1.length < edges.length ∧ split.2.length < edges.length :=
        splitAltLoop_lt a b rest
      let leftRes := sortByPosFuel fuel split.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hBoth.1 bound))
      let rightRes := sortByPosFuel fuel split.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hBoth.2 bound))
      let mergeFuel := leftRes.val.length + rightRes.val.length
      let cmp := fun left right : TaggedEdge count => decide (left.pos ≤ right.pos)
      let merged := mergeLoop cmp mergeFuel leftRes.val rightRes.val []
      have hSplitOrd : Stokes.EdgeReordering (edges.map TaggedEdge.edge)
          ((split.1 ++ split.2).map TaggedEdge.edge) := by
        have h := splitAltLoop_reordering edges [] []
        rw [Append.append_nil, Append.append_nil] at h
        exact h
      have hSortOrd : Stokes.EdgeReordering ((split.1 ++ split.2).map TaggedEdge.edge)
          ((leftRes.val ++ rightRes.val).map TaggedEdge.edge) := by
        rw [Map.map_append, Map.map_append]
        exact .trans (EdgeReordering.append_right leftRes.property (split.2.map TaggedEdge.edge))
          (EdgeReordering.append_left (leftRes.val.map TaggedEdge.edge) rightRes.property)
      have hMergeOrd : Stokes.EdgeReordering ((leftRes.val ++ rightRes.val).map TaggedEdge.edge)
          (merged.map TaggedEdge.edge) :=
        mergeLoop_reordering cmp mergeFuel leftRes.val rightRes.val []
      ⟨merged, .trans hSplitOrd (.trans hSortOrd hMergeOrd)⟩

/-- Split off the maximal leading run of tagged edges sharing `target` undirected key. -/
private def splitRun (target : Nat × Nat) :
    List (TaggedEdge count) → List (TaggedEdge count) →
      List (TaggedEdge count) × List (TaggedEdge count)
  | [], revRun => (revRun.reverse, [])
  | head :: tail, revRun =>
      if undirectedKey head.edge = target then
        splitRun target tail (head :: revRun)
      else
        (revRun.reverse, head :: tail)

/-- Membership in `revRun.reverse` transfers back to `revRun`. -/
private theorem mem_of_mem_reverse {Alpha : Type} :
    ∀ (xs : List Alpha) (x : Alpha), x ∈ xs.reverse → x ∈ xs := by
  intro xs x hx
  induction xs with
  | nil => nomatch hx
  | cons h t ih =>
      rw [Reverse.reverse_cons] at hx
      rcases Membership.mem_append.mp hx with inT | inH
      · exact List.mem_cons_of_mem h (ih inT)
      · rcases Membership.mem_cons.mp inH with rfl | empty
        · exact List.mem_cons_self
        · nomatch empty

/-- Structural specification of `splitRun`: concatenation, key agreement, and head separation. -/
private theorem splitRun_spec (target : Nat × Nat) :
    ∀ (edges revRun : List (TaggedEdge count)),
      (∀ e ∈ revRun, undirectedKey e.edge = target) →
      let res := splitRun target edges revRun
      revRun.reverse ++ edges = res.1 ++ res.2 ∧
      (∀ e ∈ res.1, undirectedKey e.edge = target) ∧
      (match res.2 with | [] => True | h :: _ => undirectedKey h.edge ≠ target)
  | [], revRun, hRev => by
      refine ⟨rfl, ?_, True.intro⟩
      intro e he
      exact hRev e (mem_of_mem_reverse revRun e he)
  | head :: tail, revRun, hRev => by
      unfold splitRun
      by_cases hEq : undirectedKey head.edge = target
      · rw [ite_eq_left hEq]
        have hRev' : ∀ e ∈ head :: revRun, undirectedKey e.edge = target := by
          intro e he
          rcases Membership.mem_cons.mp he with rfl | he'
          · exact hEq
          · exact hRev e he'
        have ih := splitRun_spec target tail (head :: revRun) hRev'
        refine ⟨?_, ih.2.1, ih.2.2⟩
        rw [Reverse.reverse_cons, Append.append_assoc] at ih
        exact ih.1
      · rw [ite_eq_right hEq]
        refine ⟨rfl, ?_, hEq⟩
        intro e he
        exact hRev e (mem_of_mem_reverse revRun e he)

/-- `Pairwise` on an appended list splits into left, right, and cross relations. -/
private theorem pairwise_append {Alpha : Type} {R : Alpha → Alpha → Prop} :
    ∀ {left right : List Alpha},
      (left ++ right).Pairwise R ↔
        left.Pairwise R ∧ right.Pairwise R ∧ (∀ a ∈ left, ∀ b ∈ right, R a b)
  | [], right =>
      ⟨fun h => ⟨.nil, h, fun _ hm => by nomatch hm⟩, fun h => h.2.1⟩
  | a :: as, right => by
      constructor
      · intro h
        have ⟨hHead, hTail⟩ := List.pairwise_cons.mp h
        have ⟨hL, hR, hCross⟩ := (@pairwise_append Alpha R as right).mp hTail
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => hHead x (Membership.mem_append.mpr (Or.inl hx)), hL⟩, hR, ?_⟩
        intro x hx y hy
        rcases Membership.mem_cons.mp hx with rfl | hx'
        · exact hHead y (Membership.mem_append.mpr (Or.inr hy))
        · exact hCross x hx' y hy
      · intro ⟨hL, hR, hCross⟩
        have ⟨hAL, hAs⟩ := List.pairwise_cons.mp hL
        apply List.pairwise_cons.mpr
        constructor
        · intro y hy
          rcases Membership.mem_append.mp hy with hyL | hyR
          · exact hAL y hyL
          · exact hCross a List.mem_cons_self y hyR
        · exact (@pairwise_append Alpha R as right).mpr ⟨hAs, hR, fun x hx y hy =>
            hCross x (List.mem_cons_of_mem a hx) y hy⟩

set_option genInjectivity false in
/-- Tagged reverse search inside a single equal-key run. -/
private inductive TaggedReverseSearch (edge : OrientedEdge count) (edges : List (TaggedEdge count)) where
  /-- No tagged edge in the list is opposite to `edge`. -/
  | absent (missing : edge.reverse ∉ edges.map TaggedEdge.edge)
  /-- Retain the residual tagged list and an incidence reordering moving the opposite edge first. -/
  | found (remaining : List (TaggedEdge count))
      (length_eq : remaining.length + 1 = edges.length)
      (subset : ∀ other, other ∈ remaining → other ∈ edges)
      (ordering : Stokes.EdgeReordering (edges.map TaggedEdge.edge)
        (edge.reverse :: remaining.map TaggedEdge.edge))

/-- Find the first tagged occurrence opposite to `edge` inside a tiny equal-key run. -/
private def findReverseTagged (edge : OrientedEdge count) :
    (edges : List (TaggedEdge count)) → TaggedReverseSearch edge edges
  | [] => .absent (fun member => by nomatch member)
  | first :: rest =>
      if equal : first.edge.start = edge.finish ∧ first.edge.finish = edge.start then
        .found rest rfl (fun _ member => List.mem_cons_of_mem _ member) (by
          have equalEdge : first.edge = edge.reverse := EdgeCancellation.edge_eq_of_endpoints equal.1 equal.2
          rw [List.map_cons, equalEdge]
          exact EdgeReordering.refl _)
      else
        match findReverseTagged edge rest with
        | .absent missing => .absent (by
            intro member
            rw [List.map_cons] at member
            rcases Membership.mem_cons.mp member with same | inRest
            · exact equal ⟨congrArg OrientedEdge.start same.symm, congrArg OrientedEdge.finish same.symm⟩
            · exact missing inRest)
        | .found remaining length_eq subset ordering =>
            .found (first :: remaining) (by simp only [List.length_cons]; exact congrArg Nat.succ length_eq)
              (by
                intro other member
                rcases Membership.mem_cons.mp member with same | inRemaining
                · exact Membership.mem_cons.mpr (Or.inl same)
                · exact List.mem_cons_of_mem _ (subset other inRemaining))
              (.trans (.cons first.edge ordering) (.swap first.edge edge.reverse (remaining.map TaggedEdge.edge)))

set_option genInjectivity false in
/-- Cancellation certificate preserving position tags on both boundary and internal representatives. -/
private structure TaggedCancellation (edges : List (TaggedEdge count)) where
  /-- Unpaired tagged boundary occurrences. -/
  boundary : List (TaggedEdge count)
  /-- First-occurrence tagged representative of each canceled pair. -/
  internalEdges : List (TaggedEdge count)
  /-- Exact edge reordering into boundary followed by paired internal edges. -/
  incidence : Stokes.EdgeReordering (edges.map TaggedEdge.edge)
    (boundary.map TaggedEdge.edge ++ Stokes.pairedEdgeOccurrences (internalEdges.map TaggedEdge.edge))
  /-- Every retained tagged boundary edge occurred in the input list. -/
  boundary_subset : ∀ item, item ∈ boundary → item ∈ edges
  /-- No two retained boundary occurrences are mutually opposite. -/
  noReversePair : (boundary.map TaggedEdge.edge).Pairwise (fun left right => left ≠ right.reverse)

/-- Cancel opposite tagged occurrences inside a single equal-key run, keeping the earlier tagged representative. -/
private def cancelTaggedRunFuel :
    (fuel : Nat) → (edges : List (TaggedEdge count)) → edges.length ≤ fuel → TaggedCancellation edges
  | 0, [], _ => ⟨[], [], .nil, (fun _ h => by nomatch h), .nil⟩
  | 0, _ :: _, bound => False.elim (Nat.not_succ_le_zero _ bound)
  | _ + 1, [], _ => ⟨[], [], .nil, (fun _ h => by nomatch h), .nil⟩
  | fuel + 1, item :: rest, bound =>
      match findReverseTagged item.edge rest with
      | .absent missing =>
          let tail := cancelTaggedRunFuel fuel rest (Nat.le_of_succ_le_succ bound)
          { boundary := item :: tail.boundary
            internalEdges := tail.internalEdges
            incidence := .cons item.edge tail.incidence
            boundary_subset := fun other member => by
              rcases Membership.mem_cons.mp member with rfl | inTail
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem item (tail.boundary_subset other inTail)
            noReversePair := .cons (by
              intro other member same
              apply missing
              have reversed : item.edge.reverse = other := by rw [same, OrientedEdge.reverse_reverse]
              rw [reversed]
              obtain ⟨t, ht, hEq⟩ := Map.mem_map.mp member
              exact Map.mem_map.mpr ⟨t, tail.boundary_subset t ht, hEq⟩) tail.noReversePair }
      | .found remaining length_eq subset ordering =>
          have remainingBound : remaining.length ≤ fuel := by
            have smaller := Nat.le_of_succ_le_succ bound
            omega0
          let tail := cancelTaggedRunFuel fuel remaining remainingBound
          { boundary := tail.boundary
            internalEdges := item :: tail.internalEdges
            incidence := .trans (.cons item.edge ordering)
              (.trans (.cons item.edge (.cons item.edge.reverse tail.incidence)) (by
                simpa only [List.map_cons, List.cons_append, List.nil_append, Stokes.pairedEdgeOccurrences,
                  Append.append_assoc] using
                  EdgeReordering.append_swap [item.edge, item.edge.reverse] (tail.boundary.map TaggedEdge.edge)
                    (Stokes.pairedEdgeOccurrences (tail.internalEdges.map TaggedEdge.edge))))
            boundary_subset := fun other member =>
              List.mem_cons_of_mem item (subset other (tail.boundary_subset other member))
            noReversePair := tail.noReversePair }

/-- Combine tagged cancellations of two disjoint-key blocks. -/
private def combineTagged {first second : List (TaggedEdge count)}
    (left : TaggedCancellation first) (right : TaggedCancellation second)
    (disjoint : ∀ a ∈ left.boundary.map TaggedEdge.edge, ∀ b ∈ right.boundary.map TaggedEdge.edge, a ≠ b.reverse) :
    TaggedCancellation (first ++ second) where
  boundary := left.boundary ++ right.boundary
  internalEdges := left.internalEdges ++ right.internalEdges
  incidence := by
    rw [Map.map_append, Map.map_append, Map.map_append, pairedEdgeOccurrences_append]
    have h1 : Stokes.EdgeReordering (first.map TaggedEdge.edge ++ second.map TaggedEdge.edge)
        ((left.boundary.map TaggedEdge.edge ++ Stokes.pairedEdgeOccurrences (left.internalEdges.map TaggedEdge.edge)) ++
          (right.boundary.map TaggedEdge.edge ++
            Stokes.pairedEdgeOccurrences (right.internalEdges.map TaggedEdge.edge))) :=
      .trans (EdgeReordering.append_right left.incidence (second.map TaggedEdge.edge))
        (EdgeReordering.append_left _ right.incidence)
    have hSwap := EdgeReordering.append_swap
      (Stokes.pairedEdgeOccurrences (left.internalEdges.map TaggedEdge.edge))
      (right.boundary.map TaggedEdge.edge)
      (Stokes.pairedEdgeOccurrences (right.internalEdges.map TaggedEdge.edge))
    have h2 := EdgeReordering.append_left (left.boundary.map TaggedEdge.edge) hSwap
    refine .trans h1 ?_
    simpa only [Append.append_assoc] using h2
  boundary_subset := fun item member => by
    rcases Membership.mem_append.mp member with inLeft | inRight
    · exact Membership.mem_append.mpr (Or.inl (left.boundary_subset item inLeft))
    · exact Membership.mem_append.mpr (Or.inr (right.boundary_subset item inRight))
  noReversePair := by
    rw [Map.map_append]
    exact pairwise_append.mpr ⟨left.noReversePair, right.noReversePair, disjoint⟩

/-- Cancel a `(undirectedKey, pos)`-sorted tagged edge list run-by-run. -/
private def cancelSortedFuel :
    (fuel : Nat) → (edges : List (TaggedEdge count)) →
      edges.length ≤ fuel → edges.Pairwise taggedKeyLe → TaggedCancellation edges
  | 0, [], _, _ => ⟨[], [], .nil, (fun _ h => by nomatch h), .nil⟩
  | 0, _ :: _, bound, _ => False.elim (Nat.not_succ_le_zero _ bound)
  | _ + 1, [], _, _ => ⟨[], [], .nil, (fun _ h => by nomatch h), .nil⟩
  | fuel + 1, head :: tail, bound, sorted => by
      let target := undirectedKey head.edge
      let split := splitRun target tail [head]
      have spec := splitRun_spec target tail [head] (fun e he => by
        rcases Membership.mem_cons.mp he with rfl | impossible
        · rfl
        · nomatch impossible)
      have hEq : head :: tail = split.1 ++ split.2 := spec.1
      have hKeys : ∀ e ∈ split.1, undirectedKey e.edge = target := spec.2.1
      have hSep : match split.2 with | [] => True | h :: _ => undirectedKey h.edge ≠ target := spec.2.2
      have hSplitPairwise : (split.1 ++ split.2).Pairwise taggedKeyLe := hEq ▸ sorted
      have ⟨_, hRestSorted, hCrossLe⟩ := pairwise_append.mp hSplitPairwise
      have hRunPos : 1 ≤ split.1.length := by
        have hMem : head ∈ split.1 ++ split.2 := hEq ▸ List.mem_cons_self
        have h1 : head ∈ split.1 := by
          rcases Membership.mem_append.mp hMem with in1 | in2
          · exact in1
          · cases hRest : split.2 with
            | nil => rw [hRest] at in2; nomatch in2
            | cons r rs =>
                rw [hRest] at hSep hRestSorted in2
                have hRNeq : undirectedKey r.edge ≠ target := hSep
                rcases Membership.mem_cons.mp in2 with rfl | inRs
                · exact False.elim (hRNeq rfl)
                · have hHeadLe : taggedKeyLe head r := by
                    have hAll := (List.pairwise_cons.mp sorted).1
                    have hRInTail : r ∈ tail := by
                      have hRIn := hEq.symm ▸ Membership.mem_append.mpr (Or.inr (hRest ▸ List.mem_cons_self))
                      rcases Membership.mem_cons.mp hRIn with rfl | inT
                      · exact False.elim (hRNeq rfl)
                      · exact inT
                    exact hAll r hRInTail
                  have hRLeHead : taggedKeyLe r head := (List.pairwise_cons.mp hRestSorted).1 head inRs
                  exact False.elim (hRNeq (pairKeyLe_antisymm hRLeHead hHeadLe))
        cases hRun : split.1 with
        | nil => rw [hRun] at h1; nomatch h1
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hRestLen : split.2.length ≤ fuel := by
        have hLen : (head :: tail).length = split.1.length + split.2.length := by
          rw [hEq, Append.length_append]
        simp only [List.length_cons] at hLen bound
        omega0
      let runCancel := cancelTaggedRunFuel split.1.length split.1 (Nat.le_refl _)
      let restCancel := cancelSortedFuel fuel split.2 hRestLen hRestSorted
      have hDisjoint : ∀ a ∈ runCancel.boundary.map TaggedEdge.edge,
          ∀ b ∈ restCancel.boundary.map TaggedEdge.edge, a ≠ b.reverse := by
        intro a ha b hb hEqRev
        obtain ⟨ta, hta, rfl⟩ := Map.mem_map.mp ha
        obtain ⟨tb, htb, rfl⟩ := Map.mem_map.mp hb
        have ha1 : ta ∈ split.1 := runCancel.boundary_subset ta hta
        have hb2 : tb ∈ split.2 := restCancel.boundary_subset tb htb
        have hKeyA : undirectedKey ta.edge = target := hKeys ta ha1
        have hKeyB : undirectedKey tb.edge = target := by
          have := congrArg undirectedKey hEqRev
          rw [undirectedKey_reverse] at this
          exact this.symm.trans hKeyA
        cases hRest : split.2 with
        | nil => rw [hRest] at hb2; nomatch hb2
        | cons r rs =>
            rw [hRest] at hSep hRestSorted hb2 hCrossLe
            have hRNeq : undirectedKey r.edge ≠ target := hSep
            have hAR : taggedKeyLe ta r := hCrossLe ta ha1 r List.mem_cons_self
            unfold taggedKeyLe at hAR
            rw [hKeyA] at hAR
            rcases Membership.mem_cons.mp hb2 with rfl | inRs
            · exact hRNeq hKeyB
            · have hRB : taggedKeyLe r tb := (List.pairwise_cons.mp hRestSorted).1 tb inRs
              unfold taggedKeyLe at hRB
              rw [hKeyB] at hRB
              exact hRNeq (pairKeyLe_antisymm hRB hAR)
      let combined := combineTagged runCancel restCancel hDisjoint
      exact hEq.symm ▸ combined

/-- Opposite-edge inequality is symmetric. -/
private theorem ne_reverse_symm {a b : OrientedEdge count} (h : a ≠ b.reverse) : b ≠ a.reverse := by
  intro eq
  apply h
  rw [eq, OrientedEdge.reverse_reverse]

/-- Cancel opposite edge occurrences in `O(E log E)` time, restoring exact original first-occurrence order. -/
public def cancelEdgesSorted (edges : List (OrientedEdge count)) : EdgeCancellation edges :=
  let tagged := tagPositions edges 0
  have hTagMap : tagged.map TaggedEdge.edge = edges := map_tagPositions edges 0
  let sorted := sortByKeyFuel tagged.length tagged (Nat.le_refl _)
  let canceled := cancelSortedFuel sorted.val.length sorted.val (Nat.le_refl _) sorted.property.2
  let orderedBoundary := sortByPosFuel canceled.boundary.length canceled.boundary (Nat.le_refl _)
  let orderedInternal := sortByPosFuel canceled.internalEdges.length canceled.internalEdges (Nat.le_refl _)
  have hInc : Stokes.EdgeReordering edges
      (orderedBoundary.val.map TaggedEdge.edge ++
        Stokes.pairedEdgeOccurrences (orderedInternal.val.map TaggedEdge.edge)) :=
    .trans (hTagMap ▸ sorted.property.1)
      (.trans canceled.incidence
        (.trans (EdgeReordering.append_right orderedBoundary.property _)
          (EdgeReordering.append_left _ (pairedEdgeOccurrences_reordering orderedInternal.property))))
  { boundary := orderedBoundary.val.map TaggedEdge.edge
    internalEdges := orderedInternal.val.map TaggedEdge.edge
    incidence := hInc
    boundary_subset := fun edge member => by
      have inCanceled := reordering_mem orderedBoundary.property edge member
      obtain ⟨t, ht, rfl⟩ := Map.mem_map.mp inCanceled
      have inSorted : t.edge ∈ sorted.val.map TaggedEdge.edge :=
        Map.mem_map.mpr ⟨t, canceled.boundary_subset t ht, rfl⟩
      exact hTagMap ▸ reordering_mem sorted.property.1 t.edge inSorted
    noReversePair := pairwise_of_reordering ne_reverse_symm orderedBoundary.property canceled.noReversePair }

/-- Build an indexed triangulation using `O(E log E)` sorted internal-edge cancellation. -/
public def triangulateFacesSorted {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) : Stokes.Triangulation vertexCount faceCount :=
  let cancellation := cancelEdgesSorted (Stokes.triangleEdgeOccurrences faces)
  { faces := faces
    boundary := cancellation.boundary
    internalEdges := cancellation.internalEdges
    incidence := cancellation.incidence }

/-- Sorted triangulation preserves the supplied face table identically. -/
public theorem triangulateFacesSorted_faces {vertexCount faceCount : Nat}
    (faces : Fin faceCount → Stokes.OrientedTriangle vertexCount) (index : Fin faceCount) :
    (triangulateFacesSorted faces).faces index = faces index := by
  unfold triangulateFacesSorted
  rfl

end Purelib.Topology.Mesh.EdgeCancellation.Sorted
