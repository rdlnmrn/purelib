module

public import Purelib.GameTheory.Bimatrix.LabelPivot
import Purelib.GameTheory.Bimatrix.ParityGraph
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! The two-sided pivot graph on basis pairs and finding the other complementary endpoint of a dropped label. -/

public section

namespace Purelib.GameTheory.Bimatrix

open Purelib.Data.List
attribute [local instance 1100] instBEqOfDecidableEq instLawfulBEq

/-- A pair of basis indices together with the current entering label. -/
abbrev LabelState (u v s : Nat) := (Fin u × Fin v) × Fin s

namespace LabelState

variable {u v s : Nat} (P : LabelPivot u s) (Q : LabelPivot v s)

/-- At a complementary pair every label occurs in exactly one of the two bases. -/
@[expose] def Complementary (x : Fin u × Fin v) : Prop := ∀ j, P.count x.1 j + Q.count x.2 j = 1

private def left (z : LabelState u v s) (h : z.2 ∉ P.keys z.1.1) : LabelState u v s :=
  let a := P.flip ⟨z.1.1, z.2, h⟩
  ((a.index, z.1.2), a.label)

private def right (z : LabelState u v s) (h : z.2 ∉ Q.keys z.1.2) : LabelState u v s :=
  let a := Q.flip ⟨z.1.2, z.2, h⟩
  ((z.1.1, a.index), a.label)

private def choices {V : Type} (A : Prop) [Decidable A] (f : A → V) (tail : List V) : List V :=
  if h : A then f h :: tail else tail

private theorem choice_mem {V : Type} (A : Prop) [Decidable A] (f : A → V) (tail : List V) (x : V) :
    x ∈ choices A f tail ↔ (∃ h, x = f h) ∨ x ∈ tail := by
  unfold choices
  split
  · rename_i yes
    constructor
    · intro h
      exact (Membership.mem_cons.mp h).elim (fun eq => .inl ⟨yes, eq⟩) Or.inr
    · rintro (⟨_, eq⟩ | mem)
      · exact Membership.mem_cons.mpr (.inl eq)
      · exact .tail _ mem
  · rename_i no
    exact ⟨Or.inr, fun h => h.elim (fun ⟨yes, _⟩ => (no yes).elim) id⟩

private def neighbors (z : LabelState u v s) : List (LabelState u v s) :=
  choices _ (left P z) (choices _ (right Q z) [])

private theorem adjacent (z w : LabelState u v s) : w ∈ neighbors P Q z ↔
    (∃ h, w = left P z h) ∨ (∃ h, w = right Q z h) := by
  constructor
  · intro h
    rcases (choice_mem _ _ _ w).mp h with done | rest
    · exact .inl done
    · exact .inr (((choice_mem _ _ _ w).mp rest).elim id (fun x => nomatch x))
  · rintro (h | h)
    · exact (choice_mem _ _ _ w).mpr (.inl h)
    · exact (choice_mem _ _ _ w).mpr (.inr ((choice_mem _ _ _ w).mpr (.inl h)))

private theorem reverse_left (z : LabelState u v s) (h : z.2 ∉ P.keys z.1.1) :
    left P (left P z h) (P.flip ⟨_, _, h⟩).outside = z := by
  let a : Port P.keys := ⟨_, _, h⟩
  change (((P.flip (P.flip a)).index, z.1.2), (P.flip (P.flip a)).label) = z
  rw [P.reverse]

private theorem reverse_right (z : LabelState u v s) (h : z.2 ∉ Q.keys z.1.2) :
    right Q (right Q z h) (Q.flip ⟨_, _, h⟩).outside = z := by
  let a : Port Q.keys := ⟨_, _, h⟩
  change ((z.1.1, (Q.flip (Q.flip a)).index), (Q.flip (Q.flip a)).label) = z
  rw [Q.reverse]

private theorem symmetric {z w : LabelState u v s} (edge : w ∈ neighbors P Q z) : z ∈ neighbors P Q w := by
  rcases (adjacent P Q z w).mp edge with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact (adjacent _ _ _ _).mpr (.inl ⟨_, (reverse_left P z h).symm⟩)
  · exact (adjacent _ _ _ _).mpr (.inr ⟨_, (reverse_right Q z h).symm⟩)

private theorem no_loop (z : LabelState u v s) : z ∉ neighbors P Q z := by
  intro edge
  rcases (adjacent P Q z z).mp edge with ⟨h, eq⟩ | ⟨h, eq⟩
  · exact P.changes ⟨_, _, h⟩ (congrArg (fun w : LabelState u v s => w.1.1) eq.symm)
  · exact Q.changes ⟨_, _, h⟩ (congrArg (fun w : LabelState u v s => w.1.2) eq.symm)

private theorem simple (z : LabelState u v s) : (neighbors P Q z).Nodup := by
  unfold neighbors choices
  split <;> split
  · rename_i lhs rhs
    exact .cons (fun w mem eq => P.changes ⟨_, _, lhs⟩
      (congrArg (fun t : LabelState u v s => t.1.1) (eq.trans (Membership.mem_singleton.mp mem))))
      (Nodup.nodup_singleton _)
  · exact Nodup.nodup_singleton _
  · exact Nodup.nodup_singleton _
  · exact .nil

private theorem degree (z : LabelState u v s) : (neighbors P Q z).length ≤ 2 := by
  unfold neighbors choices
  split <;> split <;> simp only [List.length_cons, List.length_nil] <;> decide +kernel

private theorem degree_balance (z : LabelState u v s) :
    (neighbors P Q z).length + P.count z.1.1 z.2 + Q.count z.1.2 z.2 = 2 := by
  unfold neighbors choices LabelPivot.count
  by_cases a : z.2 ∈ P.keys z.1.1 <;> by_cases b : z.2 ∈ Q.keys z.1.2
  · rw [dite_eq_right (fun h => h a), dite_eq_right (fun h => h b), ite_eq_left a, ite_eq_left b]; rfl
  · rw [dite_eq_right (fun h => h a), dite_eq_left b, ite_eq_left a, ite_eq_right b]; rfl
  · rw [dite_eq_left a, dite_eq_right (fun h => h b), ite_eq_right a, ite_eq_left b]; rfl
  · rw [dite_eq_left a, dite_eq_left b, ite_eq_right a, ite_eq_right b]; rfl

private abbrev indices (k : Nat) := List.ofFn (fun i : Fin k => i)

private theorem listed {k : Nat} (i : Fin k) : i ∈ indices k := OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩

private def graph : ParityGraph (LabelState u v s) :=
  { vertices := Cartesian.productList (Cartesian.productList (indices u) (indices v)) (indices s)
    covers := fun w => Cartesian.productList_mem.mpr
      ⟨Cartesian.productList_mem.mpr ⟨listed w.1.1, listed w.1.2⟩, listed w.2⟩
    neighbors := neighbors P Q, degree := degree P Q, simple := simple P Q, symmetric := symmetric P Q
    loopless := no_loop P Q }

private abbrev Balanced (k : Fin s) (z : LabelState u v s) :=
  ∀ j, P.count z.1.1 j + Q.count z.1.2 j + labelCount z.2 j = 1 + labelCount k j

private theorem preserve (k : Fin s) {z w : LabelState u v s} (edge : w ∈ (graph P Q).neighbors z)
    (balanced : Balanced P Q k z) : Balanced P Q k w := by
  rcases (adjacent P Q z w).mp edge with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · intro j
    have move := P.balance ⟨z.1.1, z.2, h⟩ j
    dsimp only at move
    have before := balanced j
    change P.count (P.flip ⟨z.1.1, z.2, h⟩).index j + Q.count z.1.2 j +
      labelCount (P.flip ⟨z.1.1, z.2, h⟩).label j = _
    omega0
  · intro j
    have move := Q.balance ⟨z.1.2, z.2, h⟩ j
    dsimp only at move
    have before := balanced j
    change P.count z.1.1 j + Q.count (Q.flip ⟨z.1.2, z.2, h⟩).index j +
      labelCount (Q.flip ⟨z.1.2, z.2, h⟩).label j = _
    omega0

private def sole {V : Type} : (xs : List V) → xs.length = 1 → {v : V // xs = [v]}
  | [], h => nomatch h
  | [v], _ => ⟨v, rfl⟩
  | _ :: _ :: _, h => nomatch h

/-- Drop any specified label at a complementary pair and follow pivots to a different complementary pair. -/
def otherPair (start : Fin u × Fin v) (complete : Complementary P Q start) (k : Fin s) :
    {x : Fin u × Fin v // x ≠ start ∧ Complementary P Q x} := by
  let z : LabelState u v s := (start, k)
  let G := graph P Q
  have initial : Balanced P Q k z := fun j => congrArg (· + labelCount k j) (complete j)
  have deg : (G.neighbors z).length = 1 := by
    have bound := degree_balance P Q z
    have atMark := complete k
    change (neighbors P Q z).length + P.count start.1 k + Q.count start.2 k = 2 at bound
    change (neighbors P Q z).length = 1
    omega0
  let ⟨firstVal, firstEq⟩ := sole (G.neighbors z) deg
  let stop := G.followPath G.vertices.length z firstVal
  have ends := G.parityPath_reaches_other_odd_vertex firstEq
  have firstMem : firstVal ∈ G.neighbors z := firstEq.symm ▸ List.Mem.head _
  have conserved : Balanced P Q k stop :=
    G.followPath_preserves (preserve P Q k) G.vertices.length z firstVal (preserve P Q k firstMem initial)
  have leaf : (neighbors P Q stop).length = 1 := ends.2
  have count := degree_balance P Q stop
  have marked := conserved stop.2
  have mark_eq : stop.2 = k := by
    by_cases eq : stop.2 = k
    · exact eq
    · unfold labelCount at marked
      rw [ite_eq_left rfl, ite_eq_right eq] at marked
      omega0
  refine ⟨stop.1, fun same => ends.1 (Prod.ext same mark_eq), fun j => ?_⟩
  have equation := conserved j
  rw [mark_eq] at equation
  omega0

end LabelState

end Purelib.GameTheory.Bimatrix

end
