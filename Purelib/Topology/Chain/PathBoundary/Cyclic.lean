module

public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.Fin.Cyclic.Predecessor

/-! # Cyclic endpoint readbacks of original closed edge paths -/

public section

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)

variable {Vertex Label : Type} {edgeStart edgeFinish : Label → Vertex}

/-- Neighboring bounded reads of the original edge word have their common path endpoint. -/
private theorem adjacent : ∀ {word : List Label} {start finish : Vertex},
    PathEndpoints edgeStart edgeFinish word start finish →
    (position : Nat) → (next : position + 1 < word.length) →
      edgeFinish (word[position]'(Nat.lt_trans (Nat.lt_succ_self position) next)) =
        edgeStart (word[position + 1]'next)
  | [], _, _, _, position, next => by
      change position + 1 < 0 at next
      exact (Nat.not_lt_zero _ next).elim
  | _ :: [], _, _, _, position, next =>
      (Nat.not_lt_zero position (Nat.lt_of_succ_lt_succ next)).elim
  | head :: nextEdge :: remaining, _, _, path, 0, _ =>
      path.cons_tail.cons_start
  | head :: nextEdge :: remaining, _, _, path, position + 1, next =>
      adjacent path.cons_tail position (Nat.lt_of_succ_lt_succ next)

/-- The last bounded read of a nonempty original edge word carries the original terminal endpoint. -/
private theorem terminalRead : ∀ (head : Label) (tail : List Label) {start finish : Vertex},
    PathEndpoints edgeStart edgeFinish (head :: tail) start finish →
      edgeFinish ((head :: tail)[tail.length]'(Nat.lt_succ_self tail.length)) = finish
  | _, [], _, _, path => path.cons_tail.nil_eq
  | _, next :: remaining, _, _, path => terminalRead next remaining path.cons_tail

/-- An original closed path certifies meetings at every original cyclic occurrence.

Interior occurrences use the exact neighboring reads; the last takes the
retained closed endpoint back to the original first occurrence.
-/
theorem closed_successor {word : List Label} {base : Vertex}
    (path : PathEndpoints edgeStart edgeFinish word base base) (nonempty : 0 < word.length)
    (index : Fin word.length) :
    edgeFinish (word.get index) = edgeStart (word.get (cyclicSuccessor nonempty index)) := by
  cases word with
  | nil => exact (Nat.not_lt_zero _ nonempty).elim
  | cons head tail =>
      unfold cyclicSuccessor
      by_cases next : index.val + 1 < (head :: tail).length
      · rw [dite_eq_left next]
        exact adjacent path index.val next
      · rw [dite_eq_right next]
        have holds := index.isLt
        change index.val < tail.length + 1 at holds
        change ¬ index.val + 1 < tail.length + 1 at next
        have terminal : index = ⟨tail.length, Nat.lt_succ_self tail.length⟩ := by
          apply Fin.ext
          change index.val = tail.length
          exact Nat.le_antisymm (Nat.le_of_lt_succ holds)
            (Nat.le_of_succ_le_succ (Nat.le_of_not_gt next))
        rw [terminal]
        exact (terminalRead head tail path).trans path.cons_start

end Purelib.Topology.Chain.PathBoundary.PathEndpoints

end
