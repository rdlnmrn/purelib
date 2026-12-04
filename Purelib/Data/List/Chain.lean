module

public import Batteries.Data.List.Basic

/-!
# Bounded adjacent steps in finite list chains

The original list spine supports both inductive chain certificates and bounded
adjacent-coordinate readbacks. The conversions preserve its ordered entries.
-/

public section

namespace Purelib.Data.List.Chain

universe u

variable {Alpha : Type u} {relation : Alpha → Alpha → Prop}

/-- Adjacent relations at every bounded following coordinate certify the original list as a chain. -/
theorem of_steps (values : List Alpha)
    (steps : ∀ index : Fin values.length, ∀ following : index.val + 1 < values.length,
      relation (values[index.val]'index.isLt) (values[index.val + 1]'following)) :
    values.IsChain relation := by
  induction values with
  | nil => exact .nil
  | cons first remaining retained =>
      cases remaining with
      | nil => exact .singleton first
      | cons next tail =>
          apply List.IsChain.cons_cons
          · exact steps ⟨0, Nat.zero_lt_succ _⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          · apply retained
            intro index following
            exact steps ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩ (Nat.succ_lt_succ following)

/-- An original inductive chain certificate supplies each bounded adjacent-coordinate relation. -/
theorem step {values : List Alpha} (chain : values.IsChain relation)
    (index : Fin values.length) (following : index.val + 1 < values.length) :
    relation (values[index.val]'index.isLt) (values[index.val + 1]'following) := by
  induction chain with
  | nil => exact False.elim (Nat.not_lt_zero index.val index.isLt)
  | singleton first =>
      have impossible : index.val + 1 < 1 := following
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le index.val)) impossible)
  | cons_cons adjacent tail retained =>
      cases index with
      | mk coordinate bound =>
          cases coordinate with
          | zero => exact adjacent
          | succ coordinate =>
              exact retained ⟨coordinate, Nat.lt_of_succ_lt_succ bound⟩ (Nat.lt_of_succ_lt_succ following)

/-- Appending two nonempty original chains preserves adjacency when their actual last and first entries relate. -/
theorem append {first next : Alpha} {left right : List Alpha}
    (leftChain : (first :: left).IsChain relation) (rightChain : (next :: right).IsChain relation)
    (bridge : relation (left.getLastD first) next) :
    ((first :: left) ++ next :: right).IsChain relation := by
  induction left generalizing first with
  | nil => exact .cons_cons bridge rightChain
  | cons middle remaining retained =>
      cases leftChain with
      | cons_cons adjacent tail =>
          apply List.IsChain.cons_cons adjacent
          apply retained tail
          rewrite [List.getLastD_cons] at bridge
          exact bridge

/-- Expanding an original chain into nonempty chains preserves adjacency through their exact first and last entries.

Every source occurrence keeps its actual ordered fiber. Its head and last
readbacks identify the bridge endpoints; no enumeration or choice replaces
those original fiber lists.
-/
theorem flatMap {Beta : Type u} {sourceRelation : Beta → Beta → Prop}
    (fiber : Beta → List Alpha) (first last : Beta → Alpha)
    (heads : ∀ source, (fiber source).head? = some (first source))
    (lasts : ∀ source fallback, (fiber source).getLastD fallback = last source)
    (fibers : ∀ source, (fiber source).IsChain relation)
    (bridges : ∀ left right, sourceRelation left right → relation (last left) (first right))
    (values : List Beta) (chain : values.IsChain sourceRelation) :
    (values.flatMap fiber).IsChain relation := by
  induction values with
  | nil => exact .nil
  | cons source remaining retained =>
      cases remaining with
      | nil =>
          change (fiber source ++ []).IsChain relation
          rewrite [List.append_nil]
          exact fibers source
      | cons next tail =>
          cases chain with
          | cons_cons adjacent tailChain =>
              have remainder := retained tailChain
              have sourceHead := heads source
              have nextHead := heads next
              cases sourceFiber : fiber source with
              | nil => rewrite [sourceFiber] at sourceHead; cases sourceHead
              | cons firstSource restSource =>
                  cases nextFiber : fiber next with
                  | nil => rewrite [nextFiber] at nextHead; cases nextHead
                  | cons firstNext restNext =>
                      rewrite [nextFiber] at nextHead
                      have firstNext_eq := Option.some.inj nextHead
                      have sourceLast := lasts source firstSource
                      rewrite [sourceFiber, List.getLastD_cons] at sourceLast
                      have sourceChain := fibers source
                      rewrite [sourceFiber] at sourceChain
                      change (fiber next ++ tail.flatMap fiber).IsChain relation at remainder
                      rewrite [nextFiber] at remainder
                      change (fiber source ++ (fiber next ++ tail.flatMap fiber)).IsChain relation
                      rewrite [sourceFiber, nextFiber]
                      apply append sourceChain remainder
                      rewrite [sourceLast, firstNext_eq]
                      exact bridges source next adjacent

end Purelib.Data.List.Chain
